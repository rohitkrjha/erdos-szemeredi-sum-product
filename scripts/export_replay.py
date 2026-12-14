"""Optional recheck of the exported proof terms with Lean4Lean.

This does not build a Lean module. Run after building IndependentResults with
the lean4export and lean4lean executables on PATH. The export itself can be large.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from check_imports import require
from check_reports import AXIOMS, RESULTS, STEPS
from verify import LEAN, inputs, now, write_json

LEAN_HASH = "5045d0056413266e57c625dcd7c365b10e377c52"


def inspect(file, targets):
    names = {0: ""}
    meta = None
    seen, assumptions = set(), set()
    size = lines = 0
    digest = hashlib.sha256()
    with file.open("rb") as source:
        for lines, raw in enumerate(source, 1):
            digest.update(raw)
            size += len(raw)
            # Expressions and levels are checked by Lean4Lean below.
            if b'"ie":' in raw or b'"il":' in raw:
                continue
            obj = json.loads(raw)
            if "meta" in obj:
                require(meta is None, "duplicate export metadata")
                meta = obj["meta"]
            if "in" in obj:
                part = obj.get("str", obj.get("num"))
                prefix = names[part["pre"]]
                suffix = part.get("str", part.get("i", part.get("num")))
                require(suffix is not None, "unknown name component")
                name = (prefix + "." if prefix else "") + str(suffix)
                require(not name.startswith("OAI"), f"forbidden exported name {name}")
                require(obj["in"] not in names, "duplicate name index")
                names[obj["in"]] = name
            for kind in ("axiom", "thm", "def", "opaque"):
                if kind not in obj:
                    continue
                decl = obj[kind]
                name = names[decl["name"]]
                require(not decl.get("isUnsafe", False), f"non-total declaration {name}")
                if kind == "axiom":
                    require(name in AXIOMS and name not in assumptions, f"unexpected assumption {name}")
                    assumptions.add(name)
                if name in targets:
                    require(kind == "thm" and "value" in decl and name not in seen,
                            f"incomplete or duplicate theorem {name}")
                    seen.add(name)
    require(meta and meta["format"]["version"] == "3.1.0", "unexpected export format")
    require(meta["lean"] == {"version": "4.34.1", "githash": LEAN_HASH}, "wrong Lean version")
    require(meta["exporter"] == {"name": "lean4export", "version": "3.1.0"}, "unexpected exporter")
    require(seen == targets, f"missing declarations {targets - seen}")
    require(assumptions == AXIOMS, "unexpected assumption set")
    return {"metadata": meta, "sha256": digest.hexdigest(), "bytes": size, "lines": lines,
            "axioms": sorted(assumptions), "theorems_verified_present": sorted(seen),
            "forbidden_names": 0}


def file_hash(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for data in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(data)
    return h.hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, required=True, help="new directory for the proof export and reports")
    ap.add_argument("--direct", action="store_true", help="use the explicit LEAN_PATH from a direct build")
    args = ap.parse_args()
    out = args.output.resolve()
    require(LEAN not in out.parents and out != LEAN, "logs must be outside lean/")
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ)
    for key in ("LEAN_SRC_PATH", "LEAN_GITHASH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR"):
        env.pop(key, None)
    prefix = []
    if args.direct:
        require(env.get("LEAN_PATH"), "direct export needs the isolated LEAN_PATH")
    else:
        env.pop("LEAN_PATH", None)
        prefix = ["lake", "--no-ansi", "--no-cache", "env"]
    env["LEAN_NUM_THREADS"] = "1"
    env["LAKE_NO_CACHE"] = "1"
    before = inputs(LEAN)
    tools = {}
    for name in ("lean4export", "lean4lean"):
        binary = shutil.which(name)
        require(binary, f"expected {name} on PATH")
        tools[name] = Path(binary).resolve()
    hashes = {name: file_hash(path) for name,path in tools.items()}
    export = out / "proofs.ndjson"
    print(now(), "Exporting", *RESULTS, flush=True)
    command = prefix + [str(tools["lean4export"]),
               "IndependentResults", "--", *RESULTS]
    with export.open("wb") as data, (out / "export.log").open("wb") as status:
        subprocess.run(command, cwd=LEAN, env=env, stdin=subprocess.DEVNULL, stdout=data,
                       stderr=status, check=True)
    print(now(), "Reading exported names, theorems and assumptions", flush=True)
    audit = inspect(export, STEPS | set(RESULTS))
    audit.update({"roots": list(RESULTS), "executables_sha256": hashes,
                  "mode": "direct" if args.direct else "lake",
                  "input_digest": hashlib.sha256(before.encode()).hexdigest()})
    print(now(), "Rechecking the proof terms", audit["sha256"], flush=True)
    log = out / "lean4lean.log"
    with log.open("wb") as status:
        subprocess.run([str(tools["lean4lean"]), "--import", str(export)], cwd=LEAN,
                       env=env, stdin=subprocess.DEVNULL, stdout=status,
                       stderr=subprocess.STDOUT, check=True)
    matches = re.findall(r"^checked ([1-9]\d*) declarations$", log.read_text(), re.M)
    require(len(matches) == 1, "Lean4Lean did not report successful completion")
    require(file_hash(export) == audit["sha256"], "the export changed during replay")
    require(inputs(LEAN) == before, "sources changed during replay")
    audit["declarations_checked"] = int(matches[0])
    audit["status"] = "PASS"
    write_json(out / "export.json", audit)
    print(now(), "PASS", audit["declarations_checked"], "declarations", flush=True)


if __name__ == "__main__":
    main()
