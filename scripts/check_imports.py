"""Verify all proof sources, walk IndependentResults, and optionally match a compiled traversal.

No network access, external packages or Lake invocation is needed for the source traversal.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
ENTRY = "IndependentResults"
FIELD = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
IMPORT = re.compile(r"(?:public\s+)?import\s+(" + FIELD.pattern + r")\s*")
BANNED = re.compile(
    r"\b(?:sorry|sorryAx|axiom|axioms|admit|native_decide|unsafe|run_cmd|run_tac|"
    r"implemented_by|extern|opaque|partial|initialize|builtin_initialize)\b"
    r"|(?m:^[ \t]*(?:(?:private|noncomputable|public|protected)\s+)*constants?\s+[\w(])"
)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def uncomment(data, module):
    """Remove line comments and nested Lean block comments, preserving line breaks."""
    out = []
    depth = 0
    # No string in this project contains a delimiter, but protect quoted strings
    # from comment recognition. Leave identifiers outside of strings unchanged.
    token = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"|\n')
    pos = 0
    while pos < len(data):
        if depth:
            m = re.search(r'/-|-/|\n', data[pos:])
            if m is None:
                break
            word = m.group()
            pos += m.end()
        else:
            m = token.search(data, pos)
            if m is None:
                out.append(data[pos:])
                break
            out.append(data[pos:m.start()])
            word = m.group()
            pos = m.end()
        if word == "/-":
            depth += 1
            out.append(" ")
        elif word == "-/":
            require(depth, f"{module}: unmatched comment terminator")
            depth -= 1
        elif word == "\n":
            out.append(word)
        elif word.startswith('"'):
            out.append('""')
    require(depth == 0, f"{module}: unterminated block comment")
    return "".join(out)


def check_source(module, file):
    require(not file.is_symlink(), f"Unexpected symlink {file}")
    code = uncomment(file.read_text(encoding="utf-8"), module)
    found = BANNED.search(code)
    if found:
        raise ValueError(f"{module}: disallowed construct {found[0]}")
    imports = []
    header = True
    for number, line in enumerate(code.splitlines(), 1):
        line = line.strip()
        if not line:
            continue
        m = IMPORT.fullmatch(line)
        if m and header:
            dep = m[1]
            require(not dep.startswith("OAI"), f"{module}:{number}: forbidden import {dep}")
            imports.append(dep)
        elif re.search(r"\bimport\b", line) or (header and line in {"module", "prelude"}):
            raise ValueError(f"{module}:{number}: unrecognized module header {line!r}")
        else:
            header = False
    require(imports, f"{module}: no recognized imports")
    return imports


def closure(graph, root):
    pending, seen, external = [root], set(), set()
    while pending:
        module = pending.pop()
        require(not module.startswith("OAI"), f"forbidden module {module}")
        if module in seen:
            continue
        if module == "Mathlib" or module.startswith("Mathlib."):
            external.add(module)
            continue
        require(module in graph, f"unresolved module {module}")
        seen.add(module)
        pending.extend(graph[module])
    return seen, external


def lean_files(project):
    for directory, folders, names in os.walk(project):
        if Path(directory) == project:
            folders[:] = [f for f in folders if f not in {".lake", ".git"}]
        for folder in folders:
            path = Path(directory) / folder
            require(not path.is_symlink(), f"Unexpected symlink {path}")
        for filename in names:
            if filename.endswith(".lean"):
                yield Path(directory) / filename


def audit(project, compiled=None):
    files = {}
    for file in lean_files(project):
        path = file.relative_to(project)
        if path.parts[0] == ".lake" or path.as_posix() == "lakefile.lean":
            continue
        name = ".".join(path.with_suffix("").parts)
        require(FIELD.fullmatch(name), f"unrecognized module name {name}")
        require(not name.startswith(("OAI", "Mathlib")), f"forbidden local module {name}")
        require(name not in files, f"duplicate file for module {name}")
        files[name] = file
    graph = {m: check_source(m, f) for m, f in sorted(files.items())}
    reached, external = closure(graph, ENTRY)
    for m in set(graph) - reached:
        closure(graph, m)
    require("IndependentSource" in reached, "no independent source")
    require("CrossingProof.NoCrossing" in reached, "no independent crossing proof")
    require("BoardDirectResults" in reached, "no arithmetic application")
    require(graph.get("CrossingStatement") == ["Mathlib"], "unexpected statement imports")
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    require(all(not p["name"].startswith("OAI") for p in manifest["packages"]),
            "forbidden package in the manifest")
    config = (project / "lakefile.lean").read_text(encoding="utf-8")
    require(not re.search(r"\bOAI", config), "forbidden name in the Lake configuration")
    report = {
        "entry": ENTRY,
        "checked_local_sources": len(files),
        "reachable_local_modules": len(reached),
        "other_local_modules": sorted(set(files) - reached),
        "direct_mathlib_imports": sorted(external),
        "forbidden_module_count": 0,
        "forbidden_source_constructs": 0,
        "source_hashes": {m: hashlib.sha256(files[m].read_bytes()).hexdigest() for m in sorted(files)},
        "local_closure": sorted(reached)
    }
    if compiled is not None:
        text = compiled.read_text(encoding="utf-8")
        names = [ln[7:] for ln in text.splitlines() if ln.startswith("MODULE ")]
        require(names and len(names) == len(set(names)), "missing or repeated compiled modules")
        for name in names:
            require(not name.startswith("OAI"), f"forbidden compiled dependency {name}")
        totals = [ln for ln in text.splitlines() if ln.startswith("TOTAL ")]
        require(totals == [f"TOTAL {len(names)} imported modules"], "bad compiled total")
        require(text.splitlines()[-1] == "DEPENDENCIES PASS", "compiled traversal did not finish")
        local = [ln[6:] for ln in text.splitlines() if ln.startswith("LOCAL ")]
        if local or "REPLAY PASS" in text.splitlines():
            require(len(local) == len(reached) and set(local) == reached,
                    "unexpected modules outside the Mathlib environment")
            require("REPLAY PASS" in text.splitlines(), "incomplete kernel replay")
        require(reached == set(graph).intersection(names), "compiled and source local closures disagree")
        require(external <= set(names), "incomplete Mathlib traversal")
        report["total_import_closure"] = len(names)
        report["compiled_source_match"] = True
    return report


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--project", type=Path, default=ROOT / "lean")
    ap.add_argument("--compiled", type=Path, help="the log produced by CompiledImports.lean")
    ap.add_argument("--output", type=Path, help="optional JSON digest and module list")
    args = ap.parse_args()
    result = audit(args.project.resolve(), args.compiled)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
    print("Source modules checked", result["checked_local_sources"])
    print("Local modules reached from", ENTRY, result["reachable_local_modules"])
    if args.compiled:
        print("Modules reported by Lean, including all external dependencies", result["total_import_closure"])
        print("Source and compiled local closures agree")
    print("Forbidden imports and disallowed proof constructs found 0")
    print("PASS")


if __name__ == "__main__":
    main()
