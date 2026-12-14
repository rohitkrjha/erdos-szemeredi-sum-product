"""Check all published file hashes in a source checkout or extracted archive."""
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re

ROOT = Path(__file__).resolve().parent
LIST = ROOT / "SHA256SUMS"
REQUIRED = {
    "README.md", "CITATION.cff", "CITATION.bib", "LICENSE", "NOTICE.md", "VERIFY.md",
    "check_integrity.py", "lean/lakefile.lean", "lean/lake-manifest.json",
    "lean/lean-toolchain", "lean/IndependentResults.lean", "scripts/verify.py",
    "paper/erdos_szemeredi_sum_product_conjecture.tex",
    "paper/erdos_szemeredi_sum_product_conjecture.pdf",
    "paper/INDEX.md", "paper/check_references.py", "paper/README.md",
    "paper/Types.txt", "paper/theorems.tsv", "paper/CheckReferences.lean",
    "logs/direct/audit/report.json", "logs/lake/audit/report.json",
}


def verify():
    seen = set()
    failures = []
    for i, line in enumerate(LIST.read_text(encoding="utf-8").splitlines(), 1):
        m = re.fullmatch(r"([a-f0-9]{64})  ([-./a-zA-Z_0-9]+)", line)
        if not m:
            raise SystemExit(f"Invalid checksum entry {i}")
        digest, name = m.groups()
        rel = PurePosixPath(name)
        if (rel.is_absolute() or ".." in rel.parts or str(rel) != name or
                name in seen or name == LIST.name):
            raise SystemExit(f"Invalid or repeated path on line {i}")
        seen.add(name)
        path = ROOT / name
        if not path.is_file() or path.resolve() != path:
            failures.append(f"missing or linked file {name}")
        elif sha256(path.read_bytes()).hexdigest() != digest:
            failures.append(f"content differs for {name}")
    if not REQUIRED.issubset(seen):
        failures.append(f"required entries missing {sorted(REQUIRED - seen)}")
    if failures:
        raise SystemExit("\n".join(failures))
    print(f"PASS {len(seen)} files match SHA256SUMS")


if __name__ == "__main__":
    verify()
