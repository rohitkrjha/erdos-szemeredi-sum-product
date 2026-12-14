"""Match the names visited in Lean against all names declared in a proof export."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

from check_imports import require
from verify import write_json


def compare(names, folder):
    report = json.loads((folder / "export.json").read_text())
    require(report["status"] == "PASS", "missing successful replay")
    with names.open(encoding="utf-8") as f:
        visited = {tuple(json.loads(line)) for line in f}
    require(visited, "empty proof closure")
    strings, declarations = {0: ()}, {}
    groups = Counter()

    def record(kind, d):
        n = strings[d["name"]]
        require(n not in declarations, f"repeated declaration {n}")
        require(not d.get("isUnsafe") and d.get("safety", "safe") == "safe",
                f"non-total exported declaration {n}")
        declarations[n] = kind

    h = hashlib.sha256()
    with (folder / "proofs.ndjson").open("rb") as f:
        for raw in f:
            h.update(raw)
            if b'"ie":' in raw or b'"il":' in raw:
                continue
            obj = json.loads(raw)
            if "meta" in obj:
                continue
            if "in" in obj:
                p = obj.get("str", obj.get("num"))
                component = p["str"] if "str" in p else p["i"]
                strings[obj["in"]] = strings[p["pre"]] + (component,)
                continue
            require(len(obj) == 1, "unexpected record type")
            key, item = next(iter(obj.items()))
            if key == "inductive":
                for kind in ("types", "ctors", "recs"):
                    for decl in item[kind]:
                        record(kind, decl)
            else:
                require(key in {"thm", "def", "axiom", "opaque", "quot"}, f"unexpected record {key}")
                record(key, item)
            if key != "quot" or item["kind"] == "type":
                groups[key] += 1
    require(h.hexdigest() == report["sha256"], "the named export changed")
    missing = visited.difference(declarations)
    require(not missing, f"missing {len(missing)} proof constants, including {list(missing)[:3]}")
    require(sum(groups.values()) == report["declarations_checked"], "incorrect replay declaration count")
    extra = Counter(declarations[n] for n in set(declarations) - visited)
    result = {"status": "PASS", "proof_term_union": len(visited),
              "exported_names": len(declarations), "missing": len(missing),
              "additional_names_by_kind": dict(extra), "export_name_kinds": dict(Counter(declarations.values())),
              "checker_groups": dict(groups), "checker_total": sum(groups.values()),
              "export_sha256": h.hexdigest()}
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("names", type=Path, help="output of lean --run ExportCoverage.lean")
    ap.add_argument("folder", type=Path, help="the completed export_replay.py directory")
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    result = compare(args.names, args.folder)
    if args.output:
        write_json(args.output, result)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
