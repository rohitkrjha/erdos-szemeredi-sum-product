"""Cross-check the reports from Lean against the expected declarations."""
from pathlib import Path
import re

from check_imports import require

SCRIPTS = Path(__file__).resolve().parent
RESULTS = tuple("IndependentResults." + n for n in ("mixed", "iterated", "integers", "erdos_szemeredi"))
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
STEPS = {
    "SumProductProof.no_crossing", "Ledger.nonTree_independent", "Ledger.trace_transfer",
    "Ledger.real_test_independent", "Ledger.Least.calibrated", "Ledger.NonTree.source",
    "source_independent", "DirectResults.sparse", "DirectResults.short_lists",
    "DirectResults.bounds", "IndependentResults.bounds",
}
ADDITIONAL = {
    "SumProductProof.Kit.assembly", "SumProductProof.panel_compression",
    "SumProductProof.Scale.host_powers", "SumProductProof.Host.Fast.joint",
    "SumProductProof.Host.Fast.three", "Ledger.four_independent",
}


def axioms(text, expected):
    seen = {}
    text = re.sub(r"\[\s*\n\s*", "[", text)
    text = re.sub(r",\s*\n\s*", ", ", text)
    for line in text.strip().splitlines():
        if not line.strip():
            continue
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line.strip())
        require(match, f"unexpected axiom report line {line!r}")
        name, raw = match.groups()
        require(name not in seen and name in expected, f"unexpected axiom query {name}")
        assumptions = {s.strip() for s in raw.split(",")} if raw else set()
        require(assumptions <= AXIOMS, f"{name} has unexpected assumptions {assumptions - AXIOMS}")
        seen[name] = sorted(assumptions)
    require(set(seen) == expected, f"missing axiom queries {expected - set(seen)}")
    return seen


def verify_replay(text, expected):
    lines = text.splitlines()
    local = [ln[6:] for ln in lines if ln.startswith("LOCAL ")]
    require(set(local) == expected and len(local) == len(expected), "incorrect replay module list")
    require(lines[-2:] == ["REPLAY PASS", "DEPENDENCIES PASS"], "kernel replay incomplete")
    counts = re.findall(r"^REPLAY Input contains (\d+) modules with (\d+) distinct constants outside the base$", text, re.M)
    require(len(counts) == 1, "missing or duplicate replay summary")
    n, m = map(int, counts[0])
    require(n == len(local) and m > 0, "incorrect replay counts")
    return {"modules": n, "distinct_constants": m}


def dependencies(text, axiom_report):
    result = {}
    visits = re.findall(r"^PROOF (\S+) visited (\d+) constants$", text, re.M)
    require(len(visits) == len(RESULTS) and {n for n,_ in visits} == set(RESULTS),
            "unexpected or incomplete set of proof walks")
    for name, total in visits:
        uses = set(re.findall(r"^USES " + re.escape(name) + r" (\S+)$", text, re.M))
        require(uses == STEPS, f"unexpected proof steps for {name}")
        assumptions = re.findall(r"^ASSUMPTION " + re.escape(name) + r" (\S+)$", text, re.M)
        require(sorted(assumptions) == axiom_report[name], f"inconsistent axioms for {name}")
        require(int(total) >= len(uses), f"invalid traversal count for {name}")
        result[name] = {"constants_visited": int(total), "steps_found": sorted(uses),
                        "axioms": sorted(assumptions)}
    return result


def reports(logs, graph, replay=True):
    def read(name):
        return (logs / (name + ".log")).read_text(encoding="utf8")
    result = {}
    result["axioms"] = axioms(read("axioms"), STEPS | set(RESULTS))
    result["additional_axioms"] = axioms(read("additional-axioms"), ADDITIONAL)
    checks = read("statements")
    for root in RESULTS:
        require(re.search(r"^" + re.escape(root) + r"(?:\s|:|$)", checks, re.M), f"no printed type for {root}")
    result["types_checked"] = list(RESULTS)
    text = read("compiled-imports")
    result["proof_walks"] = dependencies(text, result["axioms"])
    if replay:
        result["kernel_replay"] = verify_replay(text, set(graph["local_closure"]))
        extra = read("additional-imports")
        other = set(graph["other_local_modules"])
        result["additional_replay"] = verify_replay(extra, other)
        primary_names = {x[7:] for x in text.splitlines() if x.startswith("MODULE ")}
        extra_names = [x[7:] for x in extra.splitlines() if x.startswith("MODULE ")]
        require(not any(n.startswith("OAI") for n in extra_names), "forbidden supplemental dependency")
        require(set(extra_names) == primary_names | other and len(set(extra_names)) == len(extra_names),
                "supplementary imports disagree with the source graph")
    return result
