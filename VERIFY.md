# Verifying the Lean proofs

The proof project is in [lean/](lean/). Its default target is [IndependentResults](lean/IndependentResults.lean). The four conclusions have no hypothesis about crossing, the existence of a price, or the validity of a comparison theorem. All three issues are resolved within the project.

## Quick checks

Use Python 3.10 or later. The verification programs use the standard library. Run the commands in the root of an unpacked copy.

```sh
python3 -B scripts/check_imports.py
python3 -B scripts/test_audit.py
python3 -B scripts/verify_saved.py
```

The first command follows imports, starting with the final results. The second tests the checks against small examples with known outcomes. The third compares the distributed records with the current input files. These checks work offline. For a new proof check, run Lean as described below.

## Rebuild and check

The [toolchain](lean/lean-toolchain) pins Lean 4.34.1. The [manifest](lean/lake-manifest.json) fixes Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and records each indirect package. Keep the manifest unchanged. On a system with elan, provision the pinned dependencies in a fresh copy of the project. The usual cache command is

```sh
(cd lean && lake exe cache get)
```

This step can require network access. For an offline check with the matching toolchain already installed, supply the exact third-party package trees and their cache under `lean/.lake/packages/`. Leave `lean/.lake/build/` absent for a fresh check. No project object file is distributed.

To check only the four results and see their assumptions, run

```sh
cd lean
lake build IndependentResults
lake env lean ../scripts/Statements.lean
lake env lean ../scripts/Axioms.lean
cd ..
```

For the full audit, start with another fresh copy, or use the first copy before running the short build. The output directory must be new.

```sh
python3 -B scripts/verify.py --fresh --output build/audit
```

The full command builds the results and four additional entry points. It checks that Lake finds all targets current. Then it asks Lean to verify the types, print the axioms, load the complete module graph and inspect the declarations used in each proof. It replays the project in the kernel over a Mathlib environment. It checks the 12 additional modules separately. Omit `--fresh` to recheck an existing build. For less memory, use the following pair of commands in place of the full command.

```sh
python3 -B scripts/verify.py --fresh --skip-replay --output build/audit-small
python3 -B scripts/replay_files.py --output build/per-file
```

The second command starts from one Mathlib environment, reads the compiled project files in dependency order and checks the declarations in the kernel. It checks a repeated theorem again under a fresh name in a temporary environment. This approach avoids keeping two full imported environments in memory at once. The two commands together perform the dependency walk and the file-by-file replay.

## What the records establish

- [Statements.lean](scripts/Statements.lean) checks four complete types. In the iterated statement it writes out the images of all functions on `Fin h`, so repeated summands and factors are included.
- [Axioms.lean](scripts/Axioms.lean) and [AdditionalAxioms.lean](scripts/AdditionalAxioms.lean) query 21 declarations. Each conclusion uses exactly `propext`, `Classical.choice` and `Quot.sound`. These are propositional extensionality, classical choice and soundness of the quotient construction.
- [check_imports.py](scripts/check_imports.py) scans all 1,116 proof sources and walks the 1,104 modules reachable from the final results. It rejects forbidden source constructs, unrecognized imports, and names beginning with `OAI`. The source scan uses the single-module-per-line import syntax of this project.
- [CompiledImports.lean](scripts/CompiledImports.lean) checks all 11,848 module names seen by Lean, including the 10,744 in the Mathlib environment. The project part of that graph agrees with the source walk. The checker also visits the constants mentioned in each proof and its type, including their transitive dependencies. For each result it verifies the presence of 11 proof steps, including the local impossibility of crossing and the construction of the arithmetic source.
- [ReplayFiles.lean](scripts/ReplayFiles.lean) rejects extra axioms and non-total project declarations. Both builds replayed all 1,116 project modules, including the supplements. In each build all 42 repeated theorem entries had the same statement and proof as the entry already in the environment. Two were already available in Mathlib, `OneHom.mk.congr_simp` and `MonoidHom.mk.congr_simp`.

The recorded [Lake build](logs/lake/clean-build.log) started from source files with a private cache of pinned third-party packages. Its [preparation record](logs/lake/fresh.log) includes the revision checks. The 1,117 Lean files counted there include the Lake configuration. It completed 10,028 jobs for the main target. The [additional build](logs/lake/audit/build.log) brought the total to 10,040. The verification script used the completed build, so its own report records that the build directory was populated when the audit began.

The [second build](logs/direct/direct.log) compiled each project file directly with `lean -j1 -DautoImplicit=false -DElab.async=false`. Four workers shared the pinned third-party cache. The direct audit reports `PASS WITHOUT REPLAY` because that invocation was followed by the [separate per-file replay](logs/direct/replay/replay.json). The additional run on the [Lake objects](logs/lake/replay/replay.json) uses the same per-file checker. Both builds used identical project sources, toolchain and manifest. The hashes cover all 1,119 inputs.

### Reproduce the direct build

Start with an unbuilt copy without a `lean/.lake` directory. Supply absolute paths to a pinned package cache outside that copy and to the toolchain's root directory. The package cache is the directory containing `mathlib`, `batteries` and the other package trees.

```sh
cd lean
python3 -B ../scripts/isolated_build.py --packages "$PACKAGES" --toolchain "$TOOLCHAIN" --workers 4
export PATH="$TOOLCHAIN/bin:$PATH"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$(python3 -B -c 'import json,sys,os
from pathlib import Path
root=Path(sys.argv[1])
print(os.pathsep.join(str(root/p["name"]/".lake/build/lib/lean") for p in json.load(open("lake-manifest.json"))["packages"]))' "$PACKAGES")"
cd ..
python3 -B scripts/verify.py --direct --skip-replay --output build/direct
python3 -B scripts/replay_files.py --direct --output build/direct-files
```

### Exported proofs

The optional external check used lean4export 3.1.0 (revision `076e8e57707e813375e8f9da8bf989799ace9680`) and Lean4Lean (revision `d51e8adaabaaed19d838adbece49757d2a770b3c`) built for the pinned Lean version. Lean4Lean implements an algorithm closely related to the usual kernel. Its result provides a second implementation check. It leaves the soundness of the kernel and the correspondence between the paper and the formal statements for separate review.

With both executables on the search path, run from the project root after a Lake build.

```sh
python3 -B scripts/export_replay.py --output build/export
(cd lean && lake env lean -j1 --run ../scripts/ExportCoverage.lean) > build/names.jsonl
python3 -B scripts/check_export_coverage.py build/names.jsonl build/export --output build/export/coverage.json
```

For a direct build use `--direct` on the exporter and the direct build's search path with `lean -j1 --run` in place of `lake env lean -j1 --run`. The raw exports are large. The records include the digests, identified theorems, assumptions, checker output and coverage reports so the exports can be regenerated.

The proof walk counts individual kernel names. The export includes extra recursors for inductive types. The second checker processes an inductive type with its constructors and recursors as one declaration, and the quotient primitives as one group. See the [Lake coverage](logs/lake/export/coverage.json) and [direct coverage](logs/direct/export/coverage.json) for the exact counts.

The two builds' elaboration settings produce different auxiliary names for proofs, simplification, additive normalization and pattern matching. The [name comparison](logs/lake/build-comparison.json) classifies the differences. Lean also [compared the kernel types](logs/lake/compiled-types.log) of 30 declarations, including all the queried theorems, and compared seven transparent definitions. All matched. The verification concerns the stated theorems. It makes no assertion that the compiled objects are byte-identical.

To repeat the comparisons, give the two JSON name lists to `python3 -B scripts/compare_builds.py DIRECT_NAMES LAKE_NAMES`. With the pinned Lean on the search path, use `lean -j1 --run scripts/CompareTypes.lean LAKE_LIB DIRECT_LIB` where each library directory is the corresponding project's `.lake/build/lib/lean`.
