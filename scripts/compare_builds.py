"""Classify differences between the proof closures of two clean builds."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

from check_imports import require
from verify import write_json


def names(path):
    raw = path.read_bytes()
    declarations = [tuple(json.loads(s)) for s in raw.splitlines()]
    require(len(declarations) == len(set(declarations)), "repeated name")
    return set(declarations), hashlib.sha256(raw).hexdigest()


def helpers(diff):
    numbers = Counter(re.sub(r'(_[0-9]+)+$', '', str(n[-1])) for n in diff)
    require(set(numbers) <= {"_proof", "_simp", "_abel", "match"}, "non-helper name differs")
    return dict(numbers)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("direct", type=Path)
    ap.add_argument("lake", type=Path)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    d, dh = names(args.direct)
    l, lh = names(args.lake)
    require(d and l, "empty dependency list")
    result = {"direct": len(d), "lake": len(l), "common": len(d & l),
              "direct_only": helpers(d - l), "lake_only": helpers(l - d),
              "direct_names_sha256": dh, "lake_names_sha256": lh}
    if args.output:
        write_json(args.output, result)
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
