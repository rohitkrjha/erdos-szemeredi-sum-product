# Sources and acknowledgments

The intellectual sources and the formal dependencies serve different purposes. The proof project depends on Lean, Mathlib, its pinned dependencies and the local files in this distribution.

## Arithmetic tensor geometry

The argument draws on OpenAI's *Arithmetic tensor geometry* and its accompanying formalization, in particular the comparison of arithmetic prices and the obstruction to a crossing. The reference revision is [`0a7d702ba75db81ba09de7600adeefcd637588c1`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence).

[CrossingStatement.lean](lean/CrossingStatement.lean) adapts the statement in [Tensor/Diagonal/PatchCrossing.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean). The declaration block is restated in the local namespace with a Mathlib import. It retains the quantifiers, table contraction, size limits, integer exponent, modulus and error. The original file has SHA-256 `2b1ee70105a507d86e6620fe2cc5563f33674f4cdb7c6ac7004daf8153d1abe6`.

The local proof uses the four-port and boundary conventions, the cut construction, panel compression and the two compression arguments of that work. Individual files give additional attribution. The proof and its connection to the four arithmetic statements are implemented in this tree. No upstream proof module is a build input. The reference distribution carries the [Apache License, Version 2.0](LICENSES/Apache-2.0.txt).

## Problem statements

The motivating statements are in Levent Alpöge's [statement archive](https://alpo.ge/statements_only.tar.gz), file `ErdosSzemeredi.lean`. The definitions of iterated sums and products in [MixedIterations.lean](lean/MixedIterations.lean) follow it. The conclusions in this distribution use existential thresholds or constants. No numerical threshold in that archive is claimed here. The archive supplies no proof step.

## Tools

The version of Lean is fixed by [lean-toolchain](lean/lean-toolchain), and [lake-manifest.json](lean/lake-manifest.json) lists the package revisions. The additional checks use the standard Lean replay API, lean4export and Lean4Lean. See [VERIFY.md](VERIFY.md) for the exact checks. These tools and dependency trees are installed separately.
