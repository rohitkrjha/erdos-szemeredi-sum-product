"""Build, traverse and verify the independent project. Run from a source distribution."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

from check_imports import audit, lean_files, require
from check_reports import reports

SCRIPTS = Path(__file__).resolve().parent
LEAN = SCRIPTS.parent / "lean"


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def inputs(project):
    files = list(lean_files(project)) + [project / "lean-toolchain", project / "lake-manifest.json"]
    return "".join(f"{digest(f)}  ./{f.relative_to(project).as_posix()}\n"
                   for f in sorted(files, key=lambda p: p.as_posix()))


def write_json(file, value):
    file.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, help="new directory for logs, defaults to a timestamped directory")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--fresh", action="store_true",
                      help="refuse to start if the project already has build output")
    mode.add_argument("--direct", action="store_true",
                      help="additional check after isolated_build.py, with lean and LEAN_PATH set by caller")
    ap.add_argument("--skip-replay", action="store_true",
                    help="skip additional kernel replay in a low-memory cross-check")
    args = ap.parse_args()
    started = now()
    out = (args.output or (SCRIPTS.parent / ("check-" + started.replace(":", "")))).resolve()
    require(out != LEAN and LEAN not in out.parents, "logs must be outside the project source directory")
    if args.fresh:
        require(not (LEAN / ".lake/build").exists(), "project already has a build directory")
    if not args.direct:
        for directory, dirs, files in os.walk(LEAN):
            if Path(directory) == LEAN:
                dirs[:] = [d for d in dirs if d not in {".lake", ".git"}]
            require(not any(".olean" in f or f.endswith(".ilean") for f in files),
                    f"stray Lean artifacts in {directory}")
    out.mkdir(parents=True, exist_ok=False)
    print("Audit directory", out, flush=True)
    env = dict(os.environ)
    if not args.direct:
        for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_GITHASH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR"):
            env.pop(k, None)
    else:
        require(env.get("LEAN_PATH"), "expected an explicit LEAN_PATH for the direct check")
    env["LAKE_NO_CACHE"] = "1"
    env.setdefault("LEAN_NUM_THREADS", "4")

    def run(name, *command):
        label = shlex.join(command)
        print(now(), label, flush=True)
        output = out / (name + ".log")
        with output.open("w", encoding="utf-8") as log:
            completed = subprocess.run(command, cwd=LEAN, env=env, stdin=subprocess.DEVNULL,
                                       stdout=log, stderr=subprocess.STDOUT)
        with (out / "commands.log").open("a", encoding="utf-8") as log:
            print(now(), "exit", completed.returncode, label, file=log)
        if completed.returncode:
            print(output.read_text(encoding="utf-8")[-2200:], file=sys.stderr)
            raise SystemExit(f"{name} failed with exit {completed.returncode}")
        return output

    before = inputs(LEAN)
    (out / "inputs.sha256").write_text(before, encoding="utf-8")
    src = audit(LEAN)
    print("All source checks passed.", src["checked_local_sources"], "project modules.", flush=True)
    build_was_empty = not (LEAN / ".lake/build").exists()
    version = run("lean-version", "lean", "--version").read_text(encoding="utf-8").strip()
    expected = (LEAN / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    require("version " + expected + "," in version, f"wrong compiler {version}")
    if not args.direct:
        lake = ("lake", "--no-cache", "--no-ansi")
        targets = ("IndependentResults", "+CrossingProof.PanelCompression",
                   "+CrossingProof.NumericalHost", "+VerifiedNonTree", "+FourPointCondition")
        run("build", *lake, "build", *targets)
        run("up-to-date", *lake, "--no-build", "build", *targets)
        command = (*lake, "env", "lean", "-j1")
    else:
        command = ("lean", "-j1")
    run("statements", *command, "../scripts/Statements.lean")
    run("axioms", *command, "../scripts/Axioms.lean")
    run("additional-axioms", *command, "../scripts/AdditionalAxioms.lean")
    extra_args = [] if args.skip_replay else ["--replay"]
    imports = run("compiled-imports", *command, "--run", "../scripts/CompiledImports.lean", *extra_args)
    graph = audit(LEAN, imports)
    require(all(graph[k] == v for k,v in src.items()), "source graph changed during verification")
    write_json(out / "imports.json", graph)
    if not args.skip_replay:
        run("additional-imports", *command, "--run", "../scripts/CompiledImports.lean",
            "--replay", "--supplements")
    result = reports(out, graph, replay=not args.skip_replay)
    require(before == inputs(LEAN), "project inputs changed during verification")
    result.update({
        "mode": "direct" if args.direct else "lake",
        "empty_build_at_invocation": build_was_empty,
        "compiler": version,
        "kernel_replay_requested": not args.skip_replay,
        "local_sources_checked": graph["checked_local_sources"],
        "reachable_project_modules": graph["reachable_local_modules"],
        "full_import_closure": graph["total_import_closure"],
        "forbidden_source_constructs": graph["forbidden_source_constructs"],
        "forbidden_modules": graph["forbidden_module_count"],
        "source_compiled_match": graph["compiled_source_match"],
        "start_utc": started, "finish_utc": now(),
        "input_digest": digest(out / "inputs.sha256"),
        "status": "PASS" if not args.skip_replay else "PASS WITHOUT REPLAY",
    })
    write_json(out / "report.json", result)
    for key in ("local_sources_checked", "reachable_project_modules", "full_import_closure",
                "forbidden_modules", "kernel_replay", "additional_replay", "status"):
        if key in result:
            print(key, result[key], flush=True)


if __name__ == "__main__":
    main()
