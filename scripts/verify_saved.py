"""Compare saved build logs to this release. To actually recheck proofs use verify.py."""
import json
from pathlib import Path
import re

from check_imports import audit, require
from check_reports import AXIOMS, RESULTS, STEPS, reports
from replay_files import verify_log
from verify import LEAN, digest, inputs

ROOT = Path(__file__).resolve().parents[1]
LOGS = ROOT / "logs"


def read(path):
    return path.read_text(encoding="utf-8")


def script_manifest():
    scripts = ROOT / "scripts"
    return "".join(f"{digest(f)}  scripts/{f.name}\n"
                   for f in sorted(scripts.iterdir()) if f.suffix in {".py", ".lean"})


def verify_saved(root=LOGS, lean=LEAN):
    project = inputs(lean)
    server = root / "lake"
    local = root / "direct"
    compiled = server / "audit" / "compiled-imports.log"
    graph = audit(lean, compiled)
    for directory in (server, local):
        require(read(directory / "build-inputs.sha256") == project, f"changed sources in {directory}")
        summary = directory / "audit"
        require(read(summary / "inputs.sha256") == project, "wrong inputs for audit")
        require(json.loads(read(summary / "imports.json")) == graph, "import lists do not match")
        require(audit(lean, summary / "compiled-imports.log") == graph, "unexpected module closure")
        report = json.loads(read(summary / "report.json"))
        require(report["mode"] == directory.name, "incorrect build mode")
        require(report["input_digest"] == digest(summary / "inputs.sha256"), "wrong input hash")
        replay = report["kernel_replay_requested"]
        require(directory == local or replay, "missing primary kernel replay")
        require(report["status"] == ("PASS" if replay else "PASS WITHOUT REPLAY"), "audit failed")
        checked = reports(summary, graph, replay=replay)
        require(all(report[k] == v for k,v in checked.items()), "inconsistent saved audit report")
        require(all(report[k] == v for k,v in {
            "local_sources_checked": graph["checked_local_sources"],
            "reachable_project_modules": graph["reachable_local_modules"],
            "full_import_closure": graph["total_import_closure"],
            "forbidden_source_constructs": 0, "forbidden_modules": 0,
            "source_compiled_match": True}.items()), "wrong audit statistics")
        print(directory.name, "checked the four types, proof dependencies and axiom reports")
        if replay:
            for section in ("kernel_replay", "additional_replay"):
                print(section, checked[section])
    require(read(server / "clean-build.exit").strip() == "0", "Lake build failed")
    require("Build completed successfully" in read(server / "clean-build.log"), "missing Lake success")
    require("Project build directory absent" in read(server / "fresh.log"), "no fresh build record")
    require(read(local / "direct.exit").strip() == "0", "direct compilation failed")
    direct = read(local / "direct.log")
    count = graph["checked_local_sources"]
    require(f"Clean direct compilation completed for all {count} modules." in direct, "incomplete build")
    modules = re.findall(r"^\d+/\d+ (\S+) [\d.]+s$", direct, re.M)
    require(len(modules) == count and set(modules) == set(graph["source_hashes"]), "wrong direct module set")
    for filename in ("axioms.log", "additional-axioms.log", "statements.log"):
        require(read(server / "audit" / filename) == read(local / "audit" / filename),
                f"inconsistent reports in {filename}")
    chosen = digest(server / "build-inputs.sha256")
    require(read(local / "replay.exit").strip() == "0", "individual replay failed")
    files = verify_log(read(local / "replay/files.log"), graph, lean)
    replay_data = json.loads(read(local / "replay/replay.json"))
    require(all(replay_data[k] == v for k,v in files.items()), "inconsistent individual replay records")
    require(replay_data["status"] == "PASS" and replay_data["input_digest"] == chosen,
            "individual replay summary does not match")
    require(files["repeated_with_different_body"] == 0, "disagreement among repeated proofs")
    require(files["base_modules"] + graph["reachable_local_modules"] == graph["total_import_closure"],
            "wrong base or module count")
    require(set(RESULTS) <= set(files["verified_theorems"]), "missing replay targets")
    print("Individual replay", files["modules_checked"], "modules,", files["distinct"], "new declarations")
    for directory in (server, local):
        require(read(directory / "export.exit").strip() == "0", "export recheck failed")
        data = json.loads(read(directory / "export/export.json"))
        require(data["status"] == "PASS" and data["input_digest"] == chosen and data["forbidden_names"] == 0,
                "export status or inputs disagree")
        require(data["axioms"] == sorted(AXIOMS) and set(data["roots"]) == set(RESULTS) and
                set(data["theorems_verified_present"]) == STEPS | set(RESULTS), "incorrect exported proofs")
        require(re.fullmatch("[0-9a-f]{64}", data["sha256"]), "malformed export hash")
        count = data["declarations_checked"]
        require(f"checked {count} declarations" in read(directory / "export/lean4lean.log").splitlines(),
                "inconsistent external replay record")
        require(data["mode"] == directory.name, "incorrect export mode")
        print(directory.name, "Lean4Lean", count, "declarations")
        counts = json.loads(read(directory / "export/coverage.json"))
        require(counts["export_sha256"] == data["sha256"] and counts["missing"] == 0,
                "incomplete coverage or changed export")
        require(counts["checker_total"] == count == sum(counts["checker_groups"].values()),
                "incorrect number of declarations checked")
        require(counts["exported_names"] == sum(counts["export_name_kinds"].values()) ==
                counts["proof_term_union"] + sum(counts["additional_names_by_kind"].values()),
                "inconsistent constant count")
        require(counts["status"] == "PASS", "export coverage failed")
        require(set(counts["additional_names_by_kind"]) <= {"recs"}, "unexpected extra declaration")
        per_proof = [r["constants_visited"] for r in json.loads(
            read(directory / "audit/report.json"))["proof_walks"].values()]
        require(counts["proof_term_union"] == max(per_proof) + len(RESULTS) - 1,
                "union does not match the four projections")
    comparison = json.loads(read(server / "build-comparison.json"))
    for directory in (server, local):
        key = directory.name
        counts = json.loads(read(directory / "export/coverage.json"))
        require(counts["proof_term_union"] == comparison[key], "wrong proof closure size")
        require(comparison[key] == comparison["common"] + sum(comparison[key + "_only"].values()),
                "wrong comparison counts")
        require(set(comparison[key + "_only"]) <= {"_proof", "_simp", "_abel", "match"},
                "unexpected non-helper difference")
    types = read(server / "compiled-types.log").splitlines()
    require(types[-1] == "MATCHED 30 declarations" and len(types) == 31, "missing comparison checks")
    common = {line.split()[1] for line in types if line.startswith("MATCH ")}
    require((set(RESULTS) | STEPS) <= common, "missing checked types")
    for directory in (server, local):
        require(read(directory / "audit.exit").strip() == "0", "audit failure")
        require("OK" in read(directory / "controls.log").splitlines(), "unsuccessful controls")
        require(read(directory / "scripts.sha256") == script_manifest(), "different audit scripts")
    print("Matched the two sets of kernel types, closure counts and scripts")
    print("PASS. The saved records agree with the sources.")


if __name__ == "__main__":
    verify_saved()
