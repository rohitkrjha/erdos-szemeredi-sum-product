"""Small controls for the audit programs. These are deliberately artificial inputs."""
import json
from pathlib import Path
import tempfile
import unittest

from check_imports import audit, check_source
from check_reports import AXIOMS, RESULTS, STEPS, axioms, dependencies, verify_replay


class ImportTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.project = Path(work.name)
        self.entry = self.project / "IndependentResults.lean"
        self.entry.write_text("/- import Ignored /- inner -/ -/\nimport IndependentSource\nimport BoardDirectResults\n")
        (self.project / "IndependentSource.lean").write_text("import CrossingProof.NoCrossing\n")
        (self.project / "CrossingProof").mkdir()
        (self.project / "CrossingProof/NoCrossing.lean").write_text("import CrossingStatement\n")
        (self.project / "CrossingStatement.lean").write_text("import Mathlib\n")
        self.leaf = self.project / "BoardDirectResults.lean"
        self.leaf.write_text("import Mathlib\n-- import Ignored\n")
        (self.project / "lakefile.lean").write_text("import Lake\n")
        (self.project / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib"}]}))

    def test_source_graph(self):
        report = audit(self.project)
        self.assertEqual(report["reachable_local_modules"], 5)
        self.assertEqual(report["other_local_modules"], [])

    def test_transitive_prefix(self):
        for name in ("OAI", "OAI.X", "OAIextension.Foo"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "forbidden import"):
                self.leaf.write_text(f"import Mathlib\nimport {name}\n")
                audit(self.project)

    def test_bad_header(self):
        for line in ("import Mathlib OAI", "import «OAI».Hidden", "import\n OAI", "import Mathlib\n/-"):
            with self.subTest(line=line), self.assertRaises(ValueError):
                self.leaf.write_text(line + "\n")
                audit(self.project)

    def test_unresolved(self):
        self.leaf.write_text("import Unknown.X\n")
        with self.assertRaisesRegex(ValueError, "unresolved"):
            audit(self.project)

    def test_unused_module_checked(self):
        (self.project / "Extra.lean").write_text("import OAI.Bad\n")
        with self.assertRaisesRegex(ValueError, "forbidden"):
            audit(self.project)

    def test_proof_tokens(self):
        for token in ("sorry", "sorryAx", "admit", "native_decide", "unsafe",
                      "axiom", "partial", "run_tac", "implemented_by", "run_cmd"):
            with self.subTest(token=token), self.assertRaisesRegex(ValueError, "disallowed"):
                self.leaf.write_text("import Mathlib\n" + token + " x\n")
                check_source("BoardDirectResults", self.leaf)

    def test_compiled_closure(self):
        modules = audit(self.project)["local_closure"] + ["Mathlib"]
        report = self.project / "imports.log"

        def check(names):
            data = "".join("MODULE " + n + "\n" for n in names)
            data += f"TOTAL {len(names)} imported modules\nDEPENDENCIES PASS\n"
            report.write_text(data)
            return audit(self.project, report)
        self.assertTrue(check(modules)["compiled_source_match"])
        for corrupt in (modules + ["OAI.Hidden"], modules + ["OAIextra"], modules[:-1],
                        modules[1:], modules + modules):
            with self.subTest(corrupt=corrupt), self.assertRaises(ValueError):
                check(corrupt)

    def test_suspicious_package(self):
        (self.project / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "OAI_tmp"}]}))
        with self.assertRaisesRegex(ValueError, "forbidden"):
            audit(self.project)


class ReportTests(unittest.TestCase):
    def test_axiom_control(self):
        sample = "'x' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        self.assertEqual(axioms(sample, {"x"})["x"], sorted(AXIOMS))
        for corrupt in ("", sample * 2, sample.replace("Quot.sound", "sorryAx"),
                        sample.replace("Quot.sound", "extraAssumption"), sample + "\nunknown\n"):
            with self.subTest(corrupt=corrupt), self.assertRaises(ValueError):
                axioms(corrupt, {"x"})

    def test_replay_control(self):
        sample = ("LOCAL A\nREPLAY Input contains 1 modules with 42 distinct constants outside the base\n"
                  "REPLAY PASS\nDEPENDENCIES PASS\n")
        self.assertEqual(verify_replay(sample, {"A"})["distinct_constants"], 42)
        for corrupt in (sample.replace("LOCAL A", "LOCAL B"), sample.replace("REPLAY PASS", ""),
                        sample.replace("1 modules", "2 modules"), sample.replace("42", "0")):
            with self.subTest(corrupt=corrupt), self.assertRaises(ValueError):
                verify_replay(corrupt, {"A"})

    def test_proof_walk_control(self):
        a = {n: sorted(AXIOMS) for n in RESULTS}
        sample = ""
        for root in RESULTS:
            sample += f"PROOF {root} visited 100 constants\n"
            sample += "".join(f"USES {root} {name}\n" for name in STEPS)
            sample += "".join(f"ASSUMPTION {root} {name}\n" for name in AXIOMS)
        self.assertEqual(len(dependencies(sample, a)), 4)
        for corrupt in (sample.replace("source_independent", "other", 1),
                        sample.replace("Quot.sound", "other", 1), sample.replace("PROOF ", "", 1)):
            with self.assertRaises(ValueError):
                dependencies(corrupt, a)


if __name__ == "__main__":
    unittest.main(verbosity=2)
