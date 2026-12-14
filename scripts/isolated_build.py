"""Clean cross-check using a pinned Lean toolchain and a compiled dependency cache.

Invoke from a source-only copy of lean/. No project oleans or Lake state are read.
This is an additional check. The normal project build uses Lake.
"""
import argparse
import concurrent.futures as futures
import heapq
import json
import os
from pathlib import Path
import re
import subprocess
import time

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--packages", type=Path, required=True)
    parser.add_argument("--toolchain", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=3)
    args = parser.parse_args()
    root = Path.cwd()
    if (root / ".lake").exists() or any(root.rglob("*.olean*")):
        raise SystemExit("This checker requires an unbuilt project.")
    if not (root / "IndependentResults.lean").exists():
        raise SystemExit("Run in the directory containing IndependentResults.lean.")
    manifest = json.loads(Path("lake-manifest.json").read_text())
    paths = []
    for pkg in manifest["packages"]:
        path = (args.packages / pkg["name"] / ".lake/build/lib/lean").resolve()
        if not path.exists() and pkg["name"] != "Cli":
            raise SystemExit(f"Missing dependency {pkg['name']}")
        if path.exists():
            paths.append(str(path))
        print("cache", pkg["name"], "pinned to", pkg["rev"])
    compiler = args.toolchain.resolve() / "bin/lean"
    version = subprocess.check_output([compiler,"--version"],text=True).strip()
    expected = Path("lean-toolchain").read_text().strip().split(":v")[-1]
    if "version " + expected + "," not in version:
        raise SystemExit("Wrong Lean version")
    print(version)
    files = { ".".join(f.with_suffix("").parts): f
              for f in Path(".").rglob("*.lean") if f.name != "lakefile.lean" }
    deps = {}
    children = {m: set() for m in files}
    for m, f in files.items():
        data = f.read_text(encoding="utf8")
        names = set(re.findall(r"^\s*(?:public )?import\s+([\w.]+)", data, re.M))
        bad = [k for k in names if k.startswith("OAI") or
               (k not in files and k != "Mathlib" and not k.startswith("Mathlib."))]
        if bad:
            raise SystemExit(f"{m} has prohibited or unresolved dependencies {bad}")
        deps[m] = names.intersection(files)
        for k in deps[m]:
            children[k].add(m)
    def distance(m):
        if m not in distances:
            distances[m] = 1 + max((distance(t) for t in children[m]), default=0)
        return distances[m]
    distances = {}
    for m in files:
        distance(m)
    build = root / ".lake/build/lib/lean"
    build.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_NUM_THREADS="1", PATH=str(compiler.parent)+os.pathsep+os.environ["PATH"],
               LEAN_PATH=os.pathsep.join([str(build), *paths]))
    for k in ["LEAN_SRC_PATH","LEAN_SYSROOT","LEAN_GITHASH"]:
        env.pop(k, None)
    print("Empty build directory. Project modules",len(files),"workers",args.workers,flush=True)
    print("Each invocation uses lean -j1 -DautoImplicit=false -DElab.async=false -o <output> <source>", flush=True)
    def run(m):
        f = files[m]
        dest = build / f.with_suffix(".olean")
        dest.parent.mkdir(parents=True,exist_ok=True)
        start = time.monotonic()
        result = subprocess.run([compiler,"-j1","-DautoImplicit=false","-DElab.async=false",
                                 "-o",dest,f],env=env,stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        return result.returncode,result.stdout,time.monotonic()-start
    waiting = [( -distance(m),m) for m in files if not deps[m]]
    heapq.heapify(waiting)
    active,done,fail = {},set(),set()
    with futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
        while waiting or active:
            while waiting and len(active)<args.workers:
                _, m = heapq.heappop(waiting)
                active[pool.submit(run,m)]=m
            completed,_ = futures.wait(active, return_when=futures.FIRST_COMPLETED)
            for task in completed:
                m=active.pop(task)
                rc,message,elapsed=task.result()
                if message.strip():
                    print(message.strip(),flush=True)
                if rc:
                    fail.add(m)
                    print("FAILED",m,rc,flush=True)
                    continue
                done.add(m)
                print(f"{len(done)}/{len(files)} {m} {elapsed:.2f}s",flush=True)
                for child in children[m]:
                    deps[child].remove(m)
                    if not deps[child]:
                        heapq.heappush(waiting,(-distance(child),child))
    if fail or len(done)!=len(files):
        raise SystemExit("Failed modules: "+str(sorted(fail)))
    print("Clean direct compilation completed for all",len(done),"modules.", flush=True)

if __name__=="__main__":
    main()
