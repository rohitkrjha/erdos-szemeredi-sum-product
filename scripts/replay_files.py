"""Replay each local .olean against a single Mathlib environment, in import order."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

from check_imports import ENTRY, audit, check_source, require
from verify import LEAN, inputs, now, write_json


def order(graph, project=LEAN):
    result, active, done = [], set(), set()

    def add(name):
        if name == "Mathlib" or name.startswith("Mathlib.") or name in done:
            return
        require(name not in active, f"cycle through {name}")
        active.add(name)
        src = project.joinpath(*name.split(".")).with_suffix(".lean")
        for parent in check_source(name, src):
            add(parent)
        active.remove(name)
        done.add(name)
        result.append(name)
    add(ENTRY)
    require(done == set(graph["local_closure"]), "wrong primary closure")
    for name in graph["other_local_modules"]:
        add(name)
    require(done == set(graph["source_hashes"]), "incomplete project")
    return result


def verify_log(log, graph, project=LEAN):
    names = order(graph, project)
    require(log.splitlines()[-1] == "REPLAY PASS", "replay unfinished")
    lines = re.findall(r"^CHECKED (\S+) (\d+) (\d+)$", log, re.M)
    require([m for m,_,_ in lines] == names, "unexpected order or missing module")
    decls = sum(int(n) for _,n,_ in lines)
    repeats = sum(int(n) for _,_,n in lines)
    checked = re.findall(r"^RECHECKED (\S+) (.+) sameProof=(true|false)$", log, re.M)
    require(len(checked) == repeats, "a repeated theorem was not separately checked")
    different = sum(1 for _,_,same in checked if same == "false")
    require(f"FILES {len(names)} DECLARATIONS {decls} REPEATED {repeats}" in log.splitlines(),
            "incorrect replay totals")
    base = re.findall(r"^BASE (\d+) modules$", log, re.M)
    require(len(base) == 1 and int(base[0]) > 0, "no base environment")
    core = sum(int(n) - int(r) for m,n,r in lines if m in graph["local_closure"])
    return {"base_modules": int(base[0]), "modules_checked": len(names),
            "declarations": decls, "repeated": repeats, "distinct": decls - repeats,
            "repeated_with_different_body": different,
            "primary_distinct": core, "supplement_distinct": decls - repeats - core,
            "verified_theorems": re.findall(r"^THEOREM (\S+)$", log, re.M)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, required=True, help="new directory for reports")
    ap.add_argument("--direct", action="store_true", help="use the isolated_build.py environment")
    args = ap.parse_args()
    out = args.output.resolve()
    require(out != LEAN and LEAN not in out.parents, "logs must be outside the source directory")
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "1"
    env["LAKE_NO_CACHE"] = "1"
    prefix = []
    if not args.direct:
        prefix = ["lake", "--no-cache", "--no-ansi", "env"]
        for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_GITHASH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR"):
            env.pop(k, None)
    else:
        require(env.get("LEAN_PATH"), "direct mode requires an explicit LEAN_PATH")
    before = inputs(LEAN)
    graph = audit(LEAN)
    names = order(graph)
    print(now(), "Replaying", len(names), "modules", flush=True)
    command = prefix + ["lean", "-j1", "--run", "../scripts/ReplayFiles.lean", *names]
    log = out / "files.log"
    with log.open("w", encoding="utf-8") as status:
        subprocess.run(command, cwd=LEAN, env=env, stdin=subprocess.DEVNULL, stdout=status,
                       stderr=subprocess.STDOUT, check=True)
    summary = verify_log(log.read_text(encoding="utf-8"), graph)
    require(before == inputs(LEAN), "project changed during verification")
    summary["input_digest"] = hashlib.sha256(before.encode()).hexdigest()
    summary["status"] = "PASS"
    write_json(out / "replay.json", summary)
    print(now(), summary, flush=True)


if __name__ == "__main__":
    main()
