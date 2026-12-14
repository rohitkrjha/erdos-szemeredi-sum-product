# Reading and checking the paper

[PDF](./erdos_szemeredi_sum_product_conjecture.pdf) · [LaTeX source](./erdos_szemeredi_sum_product_conjecture.tex) · [Index of results](INDEX.md) · [Lean types](Types.txt)

The paper is a single LaTeX article with an embedded bibliography. Page numbers coincide with the pages of the PDF. The introduction gives the four statements on pages 1 and 2 and an outline on pages 3 and 4. The PDF has bookmarks for the sections and subsections.

## The four statements

- **Theorem 1.1** gives the strict Erdős–Szemerédi inequality over the integers.
- **Theorem 1.2** allows different additive and multiplicative partners. Its real scale and integer threshold are uniform over fields of degree at most the chosen bound.
- **Theorem 1.3** uses all ordered tuples of length `h`, with repetitions. Taking the image counts distinct sums and products.
- **Corollary 1.4** specializes the mixed estimate to integers.

The convention `(A.erase 0).Nonempty` means that `A` has a nonzero element. The cardinalities in the power bounds are coerced to real numbers. The four proofs require no extra hypothesis about the existence of the price used in Section 5.

## Find a result

Run from the distribution root. These examples require only Python 3.10 or later.

```sh
python3 -B paper/check_references.py --show 1.1
python3 -B paper/check_references.py --show 6.20
python3 -B paper/check_references.py --show nc:main
python3 -B paper/check_references.py --show SumProductProof.CrossingRule
```

The checker accepts a theorem number, a LaTeX label or a fully qualified Lean name. A result can group several estimates, use different notation or state a weaker bound. The [index](INDEX.md) groups the declarations used for each result and locates them in the project. Its Appendix A lists ten steps from the crossing obstruction to the main statements.

The [tab-separated index](theorems.tsv) gives the same groups in machine-readable form. The column `chapter` identifies a numbered section or Appendix A of the index. Rows marked `text` contain supporting declarations. The mathematical article can be read independently of both indexes.

The [saved output](Types.txt) uses Lean's pretty-printer. It may omit implicit arguments and proof subterms. The source defines the notation and the precise hypotheses. In particular the four final theorems are in [IndependentResults.lean](../lean/IndependentResults.lean), and [Statements.lean](../scripts/Statements.lean) expands the two iterated set operations.

## Build the PDF and check the printed numbers

Use pdfLaTeX with Latin Modern, the AMS packages, geometry, booktabs and hyperref. The commands below run from the distribution root in a POSIX shell. The recorded build used TeX Live 2026 and pdfTeX 1.40.29. Rebuilding on other TeX installations can change page breaks and file hashes.

```sh
mkdir -p build/paper
src=erdos_szemeredi_sum_product_conjecture
(
  set -e
  cd build/paper
  cp "../../paper/$src.tex" .
  export SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1 TZ=UTC
  for pass in 1 2 3
  do
    pdflatex -file-line-error -no-shell-escape -halt-on-error -interaction=nonstopmode "$src.tex" > "pass$pass.log"
  done
)
python3 -B paper/check_references.py --aux "build/paper/$src.aux"
```

## Resolve every name in a fresh Lean environment

With dependencies prepared as in [VERIFY.md](../VERIFY.md), run from the distribution root.

```sh
mkdir -p build
(
  set -e
  cd lean
  lake build IndependentResults +CrossingProof.PanelCompression +CrossingProof.NumericalHost +FourPointCondition +VerifiedNonTree
  lake env lean -j1 ../paper/CheckReferences.lean > ../build/types.txt
)
python3 -B paper/check_references.py --types build/types.txt
```

[CheckReferences.lean](CheckReferences.lean) checks the owner of every declaration and requires theorem status for every entry attached to a numbered statement. It inspects the constants reachable from the cited declarations for extra assumptions. It imports the main results and four supplementary entry points. The main results do not import this checker.

The Python check matches the article's theorem environments, titles, source lines, numbers and labels to the companion index, then checks all groups against the tab-separated file and type report. With `--types` it also compares the freshly printed declarations with the saved report. With `--aux` it verifies the theorem numbers and page numbers emitted by LaTeX. Pagination can differ with other TeX installations. The two options can be combined. The checker does not establish mathematical equivalence between the prose and the formal types.
