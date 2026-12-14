# A proof of the Erdős–Szemerédi sum-product conjecture

**Rohit Kumar Jha** · December 2026 · Preprint and Lean formalization

[Read the paper](paper/erdos_szemeredi_sum_product_conjecture.pdf) · [Find a theorem](paper/INDEX.md) · [See the four statements](lean/IndependentResults.lean) · [Verify the proofs](VERIFY.md)

For every $\varepsilon>0$, every sufficiently large finite set $A$ of integers satisfies

$$
\max\{|A+A|, |AA|\} > |A|^{2-\varepsilon}.
$$

We prove this by allowing $A$ to have two different partners. Fix a degree bound $d$ and $\varepsilon>0$. For all sufficiently large real $N$, let $A,B,C$ have size at most $N$ in a number field of degree at most $d$. If $B$ is nonempty and $A,C$ each contain a nonzero element, then

$$
\max\left\{\frac{|A+B|}{|A|\,|B|},\frac{|AC|}{|A|\,|C|}\right\}>N^{-\varepsilon}.
$$

The bound is uniform in the number field. The thresholds and constants are existential. The repeated sums and products allow repetitions.

| Paper | Lean theorem in `IndependentResults` | Conclusion |
| --- | --- | --- |
| 1.1 | `erdos_szemeredi` | For a sufficiently large finite set of integers, the sumset or product set has size strictly greater than $\lvert A\rvert^{2-\varepsilon}$ |
| 1.2 | `mixed` | The mixed estimate above for real $N$ |
| 1.3 | `iterated` | For $h\ge 2$ and finite nonempty $A$, the larger of the two $h$-fold images has size at least $\lvert A\rvert^{h-\varepsilon}/c(d,h,\varepsilon)$ |
| 1.4 | `integers` | The mixed estimate over the integers under the same size and nonvanishing assumptions |

## Reading the proof

The introduction states the results and reduces them to one estimate at integer scales. The proof outline begins on page 3. Section 2 turns sums and products with many representations into simultaneous congruences. Sections 3–5 bound the number of solutions by putting two incompatible bounds on the same integral tensor. Sections 6–8 construct the price used in that comparison. The final page returns to the integer conjecture.

The [crossing obstruction](paper/INDEX.md#section-8) and its [proof](lean/CrossingProof/NoCrossing.lean) supply the geometry. The [source construction](lean/IndependentSource.lean) combines the geometry with the real approximation estimate.

The [paper guide](paper/README.md) explains how to look up all the formal declarations behind a numbered result. The mathematical argument adapts ideas from OpenAI's work on arithmetic tensor geometry. The project uses local proofs and Mathlib. No OAI module occurs in the import closure. See [sources and acknowledgments](NOTICE.md) for credit and the origin of the problem statements.

## Check the distribution

Run these commands from the directory containing this file with Python 3.10 or later. They work offline and require only the standard library.

```sh
python3 -B check_integrity.py
python3 -B scripts/verify_saved.py
python3 -B paper/check_references.py --show 1.1
```

The first check verifies file hashes. The second compares the recorded builds and audits against the sources. The third displays the formal statement. To run the proof checker itself, open [lean/](lean/) with the toolchain specified by [lean-toolchain](lean/lean-toolchain). The first command below provisions the pinned dependencies and may require network access.

```sh
cd lean
lake exe cache get
lake build IndependentResults
lake env lean ../scripts/Statements.lean
lake env lean ../scripts/Axioms.lean
```

[VERIFY.md](VERIFY.md) gives instructions for the full clean audit, kernel replay, offline builds with cached dependencies and additional exported proof checks. Lean 4.34.1 and the Mathlib revision are pinned. The local project starts from source.

## Recorded results

- The [compiled import check](logs/lake/audit/report.json) and [separate direct build](logs/direct/audit/report.json) agree on the 1,104 reachable local modules and 11,848 modules in the entire import closure. Twelve further local modules support supplementary results.
- Each of the four theorems uses only [propositional extensionality, classical choice and quotient soundness](logs/lake/audit/axioms.log).
- The [index](paper/theorems.tsv) maps 126 numbered results and supporting arguments to 915 distinct local declarations. The [type report](paper/Types.txt) records what Lean printed. Comparing prose with formal statements requires mathematical review.

## Citation and licensing

See [CITATION.cff](CITATION.cff) and the [BibTeX entry](CITATION.bib). Original code and checking tools use Apache-2.0. The manuscript and original documentation use CC BY 4.0. [LICENSE](LICENSE) describes the scope, including third-party material.
