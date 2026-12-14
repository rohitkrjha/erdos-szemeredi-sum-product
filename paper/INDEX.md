# Index of results

Use the number in the [paper](erdos_szemeredi_sum_product_conjecture.pdf) to find the corresponding proof. Statement titles link to the LaTeX source. Open the list below each table to see every declaration in proof order. The last column links to the exact rows in the [tab-separated index](theorems.tsv).

To print a result from the distribution root, run `python3 -B paper/check_references.py --show 1.1`. The [checking guide](README.md) explains the four formal statements and the [type report](Types.txt).

[Section 1](#section-1) · [Section 2](#section-2) · [Section 3](#section-3) · [Section 4](#section-4) · [Section 5](#section-5) · [Section 6](#section-6) · [Section 7](#section-7) · [Section 8](#section-8) · [Appendix A](#appendix-a)

## Section 1

**Introduction**

| Result | Page | Statement | First declaration | All steps |
| --- | ---: | --- | --- | ---: |
| Theorem 1.1 | 1 | [Erdős–Szemerédi sum-product conjecture](erdos_szemeredi_sum_product_conjecture.tex#L106) | [`IndependentResults.erdos_szemeredi`](../lean/IndependentResults.lean) | [1](theorems.tsv#L2) |
| Theorem 1.2 | 1 | [Mixed sum-product estimate](erdos_szemeredi_sum_product_conjecture.tex#L120) | [`IndependentResults.mixed`](../lean/IndependentResults.lean) | [1](theorems.tsv#L3) |
| Theorem 1.3 | 2 | [Repeated sums and products](erdos_szemeredi_sum_product_conjecture.tex#L153) | [`IndependentResults.iterated`](../lean/IndependentResults.lean) | [1](theorems.tsv#L4) |
| Corollary 1.4 | 2 | [Mixed estimate over the integers](erdos_szemeredi_sum_product_conjecture.tex#L162) | [`IndependentResults.integers`](../lean/IndependentResults.lean) | [1](theorems.tsv#L5) |

<details>
<summary>All declarations for Section 1</summary>

**1.1** `th:integer`

- [`IndependentResults.erdos_szemeredi`](../lean/IndependentResults.lean)

**1.2** `th:mixed`

- [`IndependentResults.mixed`](../lean/IndependentResults.lean)

**1.3** `th:many`

- [`IndependentResults.iterated`](../lean/IndependentResults.lean)

**1.4** `th:integers`

- [`IndependentResults.integers`](../lean/IndependentResults.lean)

**Support** `ch:main`

- [`RealSumProduct.floors`](../lean/RealSumProduct.lean)
- [`RealSumProduct.mixed`](../lean/RealSumProduct.lean)
- [`MixedIterations.mixed_steps`](../lean/MixedIterations.lean)
- [`MixedIterations.many_of_mixed`](../lean/MixedIterations.lean)
- [`RealSumProduct.iterated`](../lean/RealSumProduct.lean)
- [`RealSumProduct.integers`](../lean/RealSumProduct.lean)
- [`RealSumProduct.classical_bound`](../lean/RealSumProduct.lean)

</details>

## Section 2

**From collisions to congruences**

| Result | Page | Statement | First declaration | All steps |
| --- | ---: | --- | --- | ---: |
| Theorem 2.1 | 4 | [Short residue lists](erdos_szemeredi_sum_product_conjecture.tex#L342) | [`DirectResults.short_lists`](../lean/BoardDirectResults.lean) | [2](theorems.tsv#L13-L14) |
| Lemma 2.2 | 6 | [Partition preserving both entropy gaps](erdos_szemeredi_sum_product_conjecture.tex#L437) | [`RectanglePartitions.divide`](../lean/RectanglePartitions.lean) | [1](theorems.tsv#L15) |
| Lemma 2.3 | 7 | [Alignment of the two resolutions](erdos_szemeredi_sum_product_conjecture.tex#L517) | [`FiniteScales.no_mismatch`](../lean/FiniteScales.lean) | [3](theorems.tsv#L16-L18) |
| Lemma 2.4 | 7 | [Residue lists on a difficult rectangle](erdos_szemeredi_sum_product_conjecture.tex#L580) | [`FiniteScales.finite_lists`](../lean/FiniteScales.lean) | [2](theorems.tsv#L19-L20) |
| Lemma 2.5 | 8 | [Fixing the archimedean sizes](erdos_szemeredi_sum_product_conjecture.tex#L658) | [`LocalRefinement.initial`](../lean/LocalRefinement.lean) | [3](theorems.tsv#L21-L23) |
| Lemma 2.6 | 9 | [Separate partitions of the two factors](erdos_szemeredi_sum_product_conjecture.tex#L710) | [`FiniteInformation.separate_histories`](../lean/FiniteInformation.lean) | [2](theorems.tsv#L24-L25) |
| Lemma 2.7 | 10 | [Decay of valuation tails](erdos_szemeredi_sum_product_conjecture.tex#L771) | [`TailCoding.two_trits`](../lean/TailCoding.lean) | [4](theorems.tsv#L26-L29) |
| Lemma 2.8 | 11 | [Separation in a common fibre](erdos_szemeredi_sum_product_conjecture.tex#L836) | [`TailPosterior.separation`](../lean/TailPosterior.lean) | [3](theorems.tsv#L30-L32) |
| Proposition 2.9 | 11 | [Extraction of a large set of ratios](erdos_szemeredi_sum_product_conjecture.tex#L876) | [`ListsToMixed.choose_budget`](../lean/ListsToMixed.lean) | [5](theorems.tsv#L33-L37) |
| Corollary 2.10 | 12 | [The mixed estimate at integral scales](erdos_szemeredi_sum_product_conjecture.tex#L932) | [`ListsToMixed.for_exponent`](../lean/ListsToMixed.lean) | [3](theorems.tsv#L38-L40) |

<details>
<summary>All declarations for Section 2</summary>

**2.1** `lc:thm:lists`

- [`DirectResults.short_lists`](../lean/BoardDirectResults.lean)
- [`source_independent`](../lean/IndependentSource.lean)

**2.2** `ap:partition`

- [`RectanglePartitions.divide`](../lean/RectanglePartitions.lean)

**2.3** `ap:align`

- [`FiniteScales.no_mismatch`](../lean/FiniteScales.lean)
- [`InfiniteScales.no_mismatch`](../lean/InfiniteScales.lean)
- [`ComparisonEngine.align`](../lean/ComparisonEngine.lean)

**2.4** `ap:addresses`

- [`FiniteScales.finite_lists`](../lean/FiniteScales.lean)
- [`InfiniteScales.arch_lists`](../lean/InfiniteScales.lean)

**2.5** `ap:first`

- [`LocalRefinement.initial`](../lean/LocalRefinement.lean)
- [`RetainedEntropy.surviving`](../lean/RetainedEntropy.lean)
- [`LocalRefinement.Addresses.refine`](../lean/LocalRefinement.lean)

**2.6** `ap:histories`

- [`FiniteInformation.separate_histories`](../lean/FiniteInformation.lean)
- [`ProductPosterior.positive_vol`](../lean/ProductPosterior.lean)

**2.7** `ap:tails`

- [`TailCoding.two_trits`](../lean/TailCoding.lean)
- [`TailContraction.penalty_sum`](../lean/TailContraction.lean)
- [`TailContraction.contraction`](../lean/TailContraction.lean)
- [`TailContraction.moment_of_quantile`](../lean/TailContraction.lean)

**2.8** `ap:variation`

- [`TailPosterior.separation`](../lean/TailPosterior.lean)
- [`TailPosterior.at_quantile`](../lean/TailPosterior.lean)
- [`SeparateHistories.product_scale`](../lean/SeparateHistories.lean)

**2.9** `ap:main`

- [`ListsToMixed.choose_budget`](../lean/ListsToMixed.lean)
- [`LocalRefinement.choose_setup`](../lean/LocalRefinement.lean)
- [`ProductPosterior.from_failure`](../lean/ProductPosterior.lean)
- [`WeightedPlaces.extract`](../lean/WeightedPlaces.lean)
- [`ResidueSupport.extract_lists`](../lean/ResidueSupport.lean)

**2.10** `lc:cor:sp`

- [`ListsToMixed.for_exponent`](../lean/ListsToMixed.lean)
- [`ListsToMixed.asymptotic_mixed`](../lean/ListsToMixed.lean)
- [`DirectResults.bounds`](../lean/BoardDirectResults.lean)

**Support** `ch:ap`

- [`ResidueSupport.Lists`](../lean/ResidueSupport.lean)
- [`ListsToMixed.Short`](../lean/ListsToMixed.lean)
- [`ProductPosterior.scarcity_of_failure`](../lean/ProductPosterior.lean)
- [`FiniteInformation.info`](../lean/FiniteInformation.lean)
- [`FiniteInformation.vol`](../lean/FiniteInformation.lean)
- [`RectanglePartitions.Hard.exclude`](../lean/RectanglePartitions.lean)
- [`ArchimedeanLabels.parent_cover`](../lean/ArchimedeanLabels.lean)
- [`ArchimedeanLabels.eight_labels`](../lean/ArchimedeanLabels.lean)
- [`ArchimedeanLabels.far_forces_ratio`](../lean/ArchimedeanLabels.lean)
- [`ArchimedeanLabels.exceptional_eight`](../lean/ArchimedeanLabels.lean)
- [`TailCoding.conditional_prediction`](../lean/TailCoding.lean)

</details>

## Section 3

**Integer congruences and polynomial interpolation**

| Result | Page | Statement | First declaration | All steps |
| --- | ---: | --- | --- | ---: |
| Lemma 3.1 | 13 | [A basis of controlled height](erdos_szemeredi_sum_product_conjecture.tex#L981) | [`SmallBasis.make_frame`](../lean/SmallBasis.lean) | [3](theorems.tsv#L52-L54) |
| Lemma 3.2 | 13 | [Transformed grid](erdos_szemeredi_sum_product_conjecture.tex#L1042) | [`PolynomialSamples.thin`](../lean/PolynomialSamples.lean) | [4](theorems.tsv#L55-L58) |
| Lemma 3.3 | 14 | [Homogeneous rows](erdos_szemeredi_sum_product_conjecture.tex#L1106) | [`ScaledRows.row_tests`](../lean/ScaledRows.lean) | [2](theorems.tsv#L59-L60) |
| Lemma 3.4 | 15 | [One modulus for each pattern](erdos_szemeredi_sum_product_conjecture.tex#L1137) | [`IntegralContacts.clean`](../lean/IntegralContacts.lean) | [5](theorems.tsv#L61-L65) |
| Proposition 3.5 | 16 | [Integer rows of unbounded height](erdos_szemeredi_sum_product_conjecture.tex#L1204) | [`FreeRows.rich`](../lean/FreeRows.lean) | [3](theorems.tsv#L66-L68) |
| Lemma 3.6 | 17 | [Weights under substitution](erdos_szemeredi_sum_product_conjecture.tex#L1292) | [`WittGrading.Gr.add`](../lean/WittGrading.lean) | [5](theorems.tsv#L69-L73) |
| Lemma 3.7 | 17 | [A common set of monomials](erdos_szemeredi_sum_product_conjecture.tex#L1334) | [`EnergySample.moment`](../lean/EnergySample.lean) | [3](theorems.tsv#L74-L76) |
| Lemma 3.8 | 18 | [Universal divisibility](erdos_szemeredi_sum_product_conjecture.tex#L1396) | [`PivotChart.feasible`](../lean/PivotChart.lean) | [5](theorems.tsv#L77-L81) |
| Lemma 3.9 | 19 | [Translation and differentiation](erdos_szemeredi_sum_product_conjecture.tex#L1473) | [`JetBounds.jet_commute`](../lean/JetBounds.lean) | [6](theorems.tsv#L82-L87) |
| Lemma 3.10 | 19 | [Projection of large index](erdos_szemeredi_sum_product_conjecture.tex#L1502) | [`QuotientStep.Leibniz.nonzero`](../lean/QuotientStep.lean) | [6](theorems.tsv#L88-L93) |
| Proposition 3.11 | 20 | [Fixed samples for unbounded primes](erdos_szemeredi_sum_product_conjecture.tex#L1560) | [`ModularTests.transfer`](../lean/ModularTests.lean) | [4](theorems.tsv#L94-L97) |
| Lemma 3.12 | 21 | [Separating the ordinary variables](erdos_szemeredi_sum_product_conjecture.tex#L1645) | [`IntegralExpressions.pattern`](../lean/IntegralExpressions.lean) | [4](theorems.tsv#L98-L101) |
| Proposition 3.13 | 22 | [Integral tests](erdos_szemeredi_sum_product_conjecture.tex#L1715) | [`ProbeSamples.dimensions`](../lean/ProbeSamples.lean) | [7](theorems.tsv#L102-L108) |

<details>
<summary>All declarations for Section 3</summary>

**3.1** `lc:coordinates`

- [`SmallBasis.make_frame`](../lean/SmallBasis.lean)
- [`BoundedHeight.bounded`](../lean/BoundedHeight.lean)
- [`IntegerRows.one_row`](../lean/IntegerRows.lean)

**3.2** `lc:lem:grid`

- [`PolynomialSamples.thin`](../lean/PolynomialSamples.lean)
- [`SampleTangents.tangent`](../lean/SampleTangents.lean)
- [`TransformedGrid.merge`](../lean/TransformedGrid.lean)
- [`TransformedGrid.large_tests`](../lean/TransformedGrid.lean)

**3.3** `lc:lem:scale`

- [`ScaledRows.row_tests`](../lean/ScaledRows.lean)
- [`ScaledRows.power`](../lean/ScaledRows.lean)

**3.4** `lc:scheme`

- [`IntegralContacts.clean`](../lean/IntegralContacts.lean)
- [`IntegralContacts.combine`](../lean/IntegralContacts.lean)
- [`ModularProjection.project`](../lean/ModularProjection.lean)
- [`PatternModuli.make_scheme`](../lean/PatternModuli.lean)
- [`IntegerRows.strong_rows`](../lean/IntegerRows.lean)

**3.5** `lc:rich`

- [`FreeRows.rich`](../lean/FreeRows.lean)
- [`SpacedRows.get`](../lean/SpacedRows.lean)
- [`SpacedRows.finite`](../lean/SpacedRows.lean)

**3.6** `lc:wittweight`

- [`WittGrading.Gr.add`](../lean/WittGrading.lean)
- [`WittGrading.Gr.sub`](../lean/WittGrading.lean)
- [`WittGrading.Gr.mul`](../lean/WittGrading.lean)
- [`WittTools.nil`](../lean/WittTools.lean)
- [`WittTools.divisor`](../lean/WittTools.lean)

**3.7** `lc:gridcount`

- [`EnergySample.moment`](../lean/EnergySample.lean)
- [`SlotCounts.mostly_regular`](../lean/SlotCounts.lean)
- [`MonomialGrid.data`](../lean/MonomialGrid.lean)

**3.8** `lc:aux`

- [`PivotChart.feasible`](../lean/PivotChart.lean)
- [`PivotEnergy.find_one`](../lean/PivotEnergy.lean)
- [`PivotSolve.restore`](../lean/PivotSolve.lean)
- [`UniversalResidues.all_residues`](../lean/UniversalResidues.lean)
- [`UniversalResidues.uniform_auxiliary`](../lean/UniversalResidues.lean)

**3.9** `lc:jet`

- [`JetBounds.jet_commute`](../lean/JetBounds.lean)
- [`JetBounds.jet_bound`](../lean/JetBounds.lean)
- [`JetBounds.High.jet`](../lean/JetBounds.lean)
- [`ResidueJets.jet_energy`](../lean/ResidueJets.lean)
- [`WittTangents.advance`](../lean/WittTangents.lean)
- [`ResidueJets.uniform_jet`](../lean/ResidueJets.lean)

**3.10** `lc:lem:projection`

- [`QuotientStep.Leibniz.nonzero`](../lean/QuotientStep.lean)
- [`JetElimination.remove_level`](../lean/JetElimination.lean)
- [`JetElimination.remove_base`](../lean/JetElimination.lean)
- [`RootJets.root`](../lean/RootJets.lean)
- [`JetProjection.descend`](../lean/JetProjection.lean)
- [`JetProjection.project`](../lean/JetProjection.lean)

**3.11** `lc:fixed`

- [`ModularTests.transfer`](../lean/ModularTests.lean)
- [`LabelSelection.select`](../lean/LabelSelection.lean)
- [`LabelSelection.prepare`](../lean/LabelSelection.lean)
- [`SpacedRows.collect`](../lean/SpacedRows.lean)

**3.12** `lc:separate`

- [`IntegralExpressions.pattern`](../lean/IntegralExpressions.lean)
- [`PatternProbes.approximants`](../lean/PatternProbes.lean)
- [`BasePowers.separate`](../lean/BasePowers.lean)
- [`PatternProbes.build`](../lean/PatternProbes.lean)

**3.13** `lc:probes`

- [`ProbeSamples.dimensions`](../lean/ProbeSamples.lean)
- [`ProbeSize.bound`](../lean/ProbeSize.lean)
- [`ProbeSize.divisibility`](../lean/ProbeSize.lean)
- [`MatrixSavings.saving'`](../lean/MatrixSavings.lean)
- [`TaylorProbes.certify`](../lean/TaylorProbes.lean)
- [`PatternProbes.from_core`](../lean/PatternProbes.lean)
- [`IntegerTests.tests`](../lean/IntegerTests.lean)

**Support** `ch:lc`

- [`IntegralTraces.cramer_bounds`](../lean/IntegralTraces.lean)
- [`FrameVectors.field_tests`](../lean/FrameVectors.lean)
- [`UniversalResidues.Uniform`](../lean/UniversalResidues.lean)
- [`IntegerDigits.encode`](../lean/IntegerDigits.lean)
- [`IntegralExpressions.specialize_subst`](../lean/IntegralExpressions.lean)
- [`LocalInverse.inverse`](../lean/LocalInverse.lean)

</details>

## Section 4

**Recovering columns after translation**

| Result | Page | Statement | First declaration | All steps |
| --- | ---: | --- | --- | ---: |
| Lemma 4.1 | 24 | [Retraction for sign forms](erdos_szemeredi_sum_product_conjecture.tex#L1832) | [`SignSwitch.definite`](../lean/SignSwitch.lean) | [4](theorems.tsv#L115-L118) |
| Lemma 4.2 | 25 | [Dilation and triangular correction](erdos_szemeredi_sum_product_conjecture.tex#L1899) | [`Dilation.dilate`](../lean/Dilation.lean) | [4](theorems.tsv#L119-L122) |
| Lemma 4.3 | 25 | [The distribution basis](erdos_szemeredi_sum_product_conjecture.tex#L1966) | [`DistributionBasis.constants`](../lean/DistributionBasis.lean) | [5](theorems.tsv#L123-L127) |
| Proposition 4.4 | 26 | [Polarization of the recovery equations](erdos_szemeredi_sum_product_conjecture.tex#L2002) | [`WittEquivariance.equivariant`](../lean/WittEquivariance.lean) | [4](theorems.tsv#L128-L131) |
| Lemma 4.5 | 27 | [Translation in these coordinates](erdos_szemeredi_sum_product_conjecture.tex#L2085) | [`WittChart.invariant`](../lean/WittChart.lean) | [5](theorems.tsv#L132-L136) |
| Lemma 4.6 | 28 | [Sections of the restriction map](erdos_szemeredi_sum_product_conjecture.tex#L2148) | [`ChartSections.sections`](../lean/ChartSections.lean) | [4](theorems.tsv#L137-L140) |
| Proposition 4.7 | 28 | [A single recovery matrix](erdos_szemeredi_sum_product_conjecture.tex#L2189) | [`ChartChannels.intertwine`](../lean/ChartChannels.lean) | [4](theorems.tsv#L141-L144) |
| Lemma 4.8 | 29 | [Polynomial families on a line](erdos_szemeredi_sum_product_conjecture.tex#L2253) | [`ChartMaps.perturb`](../lean/ChartMaps.lean) | [6](theorems.tsv#L145-L150) |
| Lemma 4.9 | 30 | [Integral translation matrix](erdos_szemeredi_sum_product_conjecture.tex#L2310) | [`JetRecurrence.interpolate`](../lean/JetRecurrence.lean) | [6](theorems.tsv#L151-L156) |
| Proposition 4.10 | 30 | [Comparison on a line](erdos_szemeredi_sum_product_conjecture.tex#L2368) | [`PolynomialVectors.independent`](../lean/PolynomialVectors.lean) | [4](theorems.tsv#L157-L160) |
| Lemma 4.11 | 31 | [Composition and repetition](erdos_szemeredi_sum_product_conjecture.tex#L2413) | [`ArrayActions.split_error`](../lean/ArrayActions.lean) | [7](theorems.tsv#L161-L167) |
| Lemma 4.12 | 31 | [Short products and almost permutations](erdos_szemeredi_sum_product_conjecture.tex#L2446) | [`SubsetWords.digit`](../lean/SubsetWords.lean) | [8](theorems.tsv#L168-L175) |
| Proposition 4.13 | 32 | [Expansion and return](erdos_szemeredi_sum_product_conjecture.tex#L2509) | [`DyadicPlan.enter`](../lean/DyadicPlan.lean) | [10](theorems.tsv#L176-L185) |
| Theorem 4.14 | 33 | [Integral matrices with simultaneous recovery](erdos_szemeredi_sum_product_conjecture.tex#L2586) | [`PacketHeights.board_exists`](../lean/PacketHeights.lean) | [9](theorems.tsv#L186-L194) |

<details>
<summary>All declarations for Section 4</summary>

**4.1** `ea:bool`

- [`SignSwitch.definite`](../lean/SignSwitch.lean)
- [`BooleanPotential.potential`](../lean/BooleanPotential.lean)
- [`BooleanRecurrence.build`](../lean/BooleanRecurrence.lean)
- [`RepeatedRows.line`](../lean/RepeatedRows.lean)

**4.2** `ea:digit`

- [`Dilation.dilate`](../lean/Dilation.lean)
- [`LevelDiagonal.straighten`](../lean/LevelDiagonal.lean)
- [`LevelRetractions.build`](../lean/LevelRetractions.lean)
- [`SignPolarization.systems`](../lean/SignPolarization.lean)

**4.3** `ea:dist`

- [`DistributionBasis.constants`](../lean/DistributionBasis.lean)
- [`WittDual.full`](../lean/WittDual.lean)
- [`WittDual.dual_full`](../lean/WittDual.lean)
- [`WittEncoding.first_image`](../lean/WittEncoding.lean)
- [`EncodedTests.symbols`](../lean/EncodedTests.lean)

**4.4** `ea:polar`

- [`WittEquivariance.equivariant`](../lean/WittEquivariance.lean)
- [`WittEquivariance.jet_ok`](../lean/WittEquivariance.lean)
- [`ProbeConversion.convert_certificate`](../lean/ProbeConversion.lean)
- [`SignPolarization.polarize`](../lean/SignPolarization.lean)

**4.5** `ea:action`

- [`WittChart.invariant`](../lean/WittChart.lean)
- [`WittChart.project_chart`](../lean/WittChart.lean)
- [`WittChart.replace`](../lean/WittChart.lean)
- [`ChartMaps.recover`](../lean/ChartMaps.lean)
- [`ChartTriangle.triangular`](../lean/ChartTriangle.lean)

**4.6** `ea:packet`

- [`ChartSections.sections`](../lean/ChartSections.lean)
- [`ChartIndex.compare`](../lean/ChartIndex.lean)
- [`ChartIndex.removable`](../lean/ChartIndex.lean)
- [`PacketParameters.polynomial`](../lean/PacketParameters.lean)

**4.7** `ea:decoder`

- [`ChartChannels.intertwine`](../lean/ChartChannels.lean)
- [`ChartChannels.all_orders`](../lean/ChartChannels.lean)
- [`ChartTests.reading_zero`](../lean/ChartTests.lean)
- [`DecodingMatrices.decoder`](../lean/DecodingMatrices.lean)

**4.8** `ea:line`

- [`ChartMaps.perturb`](../lean/ChartMaps.lean)
- [`ChartExpansion.high`](../lean/ChartExpansion.lean)
- [`SectionLines.inside`](../lean/SectionLines.lean)
- [`CartierLines.compress`](../lean/CartierLines.lean)
- [`SectionLines.extension`](../lean/SectionLines.lean)
- [`ChartIndex.smooth`](../lean/ChartIndex.lean)

**4.9** `ea:hermite`

- [`JetRecurrence.interpolate`](../lean/JetRecurrence.lean)
- [`JetRecurrence.uniform`](../lean/JetRecurrence.lean)
- [`JetTranslation.commute`](../lean/JetTranslation.lean)
- [`JetTranslation.upper`](../lean/JetTranslation.lean)
- [`JetTranslation.inverse_int`](../lean/JetTranslation.lean)
- [`JetHeights.pay`](../lean/JetHeights.lean)

**4.10** `ea:sample`

- [`PolynomialVectors.independent`](../lean/PolynomialVectors.lean)
- [`PolynomialVectors.apply_nodes`](../lean/PolynomialVectors.lean)
- [`SmoothSections.sample`](../lean/SmoothSections.lean)
- [`JetTranslation.det`](../lean/JetTranslation.lean)

**4.11** `ea:compose`

- [`ArrayActions.split_error`](../lean/ArrayActions.lean)
- [`SectionRoutes.concatenate`](../lean/SectionRoutes.lean)
- [`SectionRoutes.direct_sum`](../lean/SectionRoutes.lean)
- [`SectionRoutes.pairing`](../lean/SectionRoutes.lean)
- [`UniformLists.align`](../lean/RouteUniformLists.lean)
- [`UniformLists.extend`](../lean/RouteUniformLists.lean)
- [`UniformLists.compose`](../lean/RouteUniformLists.lean)

**4.12** `ea:box`

- [`SubsetWords.digit`](../lean/SubsetWords.lean)
- [`SubsetWords.reach`](../lean/SubsetWords.lean)
- [`SubsetBounds.path_bound`](../lean/SubsetBounds.lean)
- [`SubsetBounds.conjugate`](../lean/SubsetBounds.lean)
- [`SubsetBox.narrow`](../lean/SubsetBox.lean)
- [`IntegerMasks.translate`](../lean/IntegerMasks.lean)
- [`SubsetBox.expanded_step`](../lean/SubsetBox.lean)
- [`SubsetBox.from_small`](../lean/SubsetBox.lean)

**4.13** `ea:expand`

- [`DyadicPlan.enter`](../lean/DyadicPlan.lean)
- [`DyadicPlan.follow`](../lean/DyadicPlan.lean)
- [`RouteMoves.compare`](../lean/RouteMoves.lean)
- [`RouteMoves.across`](../lean/RouteMoves.lean)
- [`MaskExpansion.expand`](../lean/MaskExpansion.lean)
- [`MaskExpansion.cycles`](../lean/MaskExpansion.lean)
- [`JetHeights.total_fee`](../lean/JetHeights.lean)
- [`HubRoutes.outward`](../lean/HubRoutes.lean)
- [`HubRoutes.admitted`](../lean/HubRoutes.lean)
- [`HubRoutes.round_trip`](../lean/HubRoutes.lean)

**4.14** `ea:main`

- [`PacketHeights.board_exists`](../lean/PacketHeights.lean)
- [`PacketHeights.prepare`](../lean/PacketHeights.lean)
- [`CommonRoutes.finite_system`](../lean/CommonRoutes.lean)
- [`PacketGrowth.choose`](../lean/PacketGrowth.lean)
- [`PacketHeights.exact_fee`](../lean/PacketHeights.lean)
- [`MatrixCoding.split`](../lean/MatrixCoding.lean)
- [`MatrixRoutes.split_bounds`](../lean/MatrixRoutes.lean)
- [`PacketWitness.often`](../lean/PacketWitness.lean)
- [`PacketAssembly.supply`](../lean/PacketAssembly.lean)

**Support** `ch:ea`

- [`SubsetShift.push_add`](../lean/SubsetShift.lean)
- [`SubsetShift.middle_comm`](../lean/SubsetShift.lean)
- [`SubsetShift.bracket`](../lean/SubsetShift.lean)

</details>

## Section 5

**The arithmetic comparison**

| Result | Page | Statement | First declaration | All steps |
| --- | ---: | --- | --- | ---: |
| Lemma 5.1 | 35 | [Local operations](erdos_szemeredi_sum_product_conjecture.tex#L2719) | [`Ledger.Board.Pure.factors`](../lean/LocalFactors.lean) | [6](theorems.tsv#L198-L203) |
| Lemma 5.2 | 36 | [Clearing denominators](erdos_szemeredi_sum_product_conjecture.tex#L2783) | [`Ledger.clearable`](../lean/RationalValues.lean) | [7](theorems.tsv#L204-L210) |
| Lemma 5.3 | 36 | [A small summand](erdos_szemeredi_sum_product_conjecture.tex#L2809) | [`Ledger.Book.stability`](../lean/OneDenominator.lean) | [4](theorems.tsv#L211-L214) |
| Corollary 5.4 | 36 | [A small rational error](erdos_szemeredi_sum_product_conjecture.tex#L2834) | [`Ledger.Clears.integral`](../lean/ClearSizes.lean) | [3](theorems.tsv#L215-L217) |
| Lemma 5.5 | 37 | [One large modulus](erdos_szemeredi_sum_product_conjecture.tex#L2856) | [`Ledger.divisibility`](../lean/StrongCongruence.lean) | [3](theorems.tsv#L218-L220) |
| Lemma 5.6 | 37 | [Operations preserving a bound at a prime](erdos_szemeredi_sum_product_conjecture.tex#L2913) | [`Ledger.Budget.product`](../lean/IntegerSeries.lean) | [12](theorems.tsv#L221-L232) |
| Proposition 5.7 | 38 | [Finitely many exceptional primes](erdos_szemeredi_sum_product_conjecture.tex#L2965) | [`Ledger.Plain.approximation`](../lean/SeriesCut.lean) | [10](theorems.tsv#L233-L242) |
| Lemma 5.8 | 39 | [Changing the lift](erdos_szemeredi_sum_product_conjecture.tex#L3028) | [`Ledger.Book.pure_free`](../lean/VisibleErrors.lean) | [6](theorems.tsv#L243-L248) |
| Lemma 5.9 | 39 | [Signed incidence matrices](erdos_szemeredi_sum_product_conjecture.tex#L3073) | [`Ledger.Incidence.relation`](../lean/SignedSubset.lean) | [5](theorems.tsv#L249-L253) |
| Theorem 5.10 | 40 | [Midpoint inequality](erdos_szemeredi_sum_product_conjecture.tex#L3099) | [`Ledger.Tight.send`](../lean/ThroughEndpoint.lean) | [12](theorems.tsv#L254-L265) |
| Lemma 5.11 | 41 | [Choosing the placement](erdos_szemeredi_sum_product_conjecture.tex#L3230) | [`Ledger.Bend.finite_total`](../lean/DifferenceMass.lean) | [9](theorems.tsv#L266-L274) |
| Proposition 5.12 | 43 | [Price of the first blocks](erdos_szemeredi_sum_product_conjecture.tex#L3342) | [`StackUpper.supply`](../lean/BoardStackUpper.lean) | [10](theorems.tsv#L275-L284) |
| Lemma 5.13 | 43 | [Bounded cost of marking](erdos_szemeredi_sum_product_conjecture.tex#L3418) | [`IntegralCombination.exists_coeff`](../lean/IntegralCombination.lean) | [9](theorems.tsv#L285-L293) |
| Lemma 5.14 | 44 | [Recovering the missing position](erdos_szemeredi_sum_product_conjecture.tex#L3491) | [`DenseOffsets.exists_code`](../lean/DenseOffsets.lean) | [7](theorems.tsv#L294-L300) |
| Lemma 5.15 | 45 | [The common error in both recoveries](erdos_szemeredi_sum_product_conjecture.tex#L3596) | [`GoodTerms.raw_sum`](../lean/GoodTerms.lean) | [6](theorems.tsv#L301-L306) |
| Lemma 5.16 | 46 | [Two matrix ranks of the error](erdos_szemeredi_sum_product_conjecture.tex#L3632) | [`HybridWords.first`](../lean/HybridWords.lean) | [8](theorems.tsv#L307-L314) |
| Proposition 5.17 | 46 | [Cost of either discrepancy](erdos_szemeredi_sum_product_conjecture.tex#L3674) | [`PacketVolume.polynomial`](../lean/BoardPacketVolume.lean) | [8](theorems.tsv#L315-L322) |
| Proposition 5.18 | 47 | [Incompatible prices](erdos_szemeredi_sum_product_conjecture.tex#L3725) | [`WordAction.apply_test`](../lean/BoardWordAction.lean) | [10](theorems.tsv#L323-L332) |
| Theorem 5.19 | 48 | [The short-list bound from the price inequalities](erdos_szemeredi_sum_product_conjecture.tex#L3775) | [`BaseScale.choose`](../lean/BoardBaseScale.lean) | [10](theorems.tsv#L333-L342) |

<details>
<summary>All declarations for Section 5</summary>

**5.1** `ar:pure`

- [`Ledger.Board.Pure.factors`](../lean/LocalFactors.lean)
- [`Ledger.Board.Pure.lift`](../lean/LocalFactors.lean)
- [`Ledger.Board.res_pull_mul`](../lean/BoardKernel.lean)
- [`Ledger.Board.Res.trans`](../lean/KernelLaws.lean)
- [`Ledger.Board.Res.tmul`](../lean/KernelLaws.lean)
- [`Ledger.Board.Res.pow`](../lean/KernelLaws.lean)

**5.2** `ar:rational`

- [`Ledger.clearable`](../lean/RationalValues.lean)
- [`Ledger.Clears.unique`](../lean/RationalValues.lean)
- [`Ledger.Book.of_clear`](../lean/RationalValues.lean)
- [`Ledger.Book.qscale`](../lean/RationalRules.lean)
- [`Ledger.Book.qcontract`](../lean/RationalKernels.lean)
- [`Ledger.Book.qpair`](../lean/RationalKernels.lean)
- [`Ledger.Book.qpow`](../lean/RationalRules.lean)

**5.3** `ar:small`

- [`Ledger.Book.stability`](../lean/OneDenominator.lean)
- [`Ledger.early_bound`](../lean/WordParts.lean)
- [`Ledger.late_bound`](../lean/WordParts.lean)
- [`Ledger.Tested.small`](../lean/SmallRemainder.lean)

**5.4** `ar:project`

- [`Ledger.Clears.integral`](../lean/ClearSizes.lean)
- [`Ledger.Clears.size`](../lean/ClearSizes.lean)
- [`Ledger.Tested.real_lift`](../lean/MarkedEstimate.lean)

**5.5** `ar:mod`

- [`Ledger.divisibility`](../lean/StrongCongruence.lean)
- [`Ledger.pay`](../lean/StrongCongruence.lean)
- [`Ledger.Tested.congruence`](../lean/LargeModulus.lean)

**5.6** `ar:calc`

- [`Ledger.Budget.product`](../lean/IntegerSeries.lean)
- [`Ledger.Plain.move`](../lean/IntegerSeries.lean)
- [`Ledger.Plain.add`](../lean/SeriesAddition.lean)
- [`Ledger.Plain.root`](../lean/SeriesPowers.lean)
- [`Ledger.Ride.add`](../lean/WireAddition.lean)
- [`Ledger.Ride.root`](../lean/WireRoots.lean)
- [`Ledger.Tight.root`](../lean/ClosedBounds.lean)
- [`Ledger.Tight.sum`](../lean/ClosedSum.lean)
- [`Ledger.Lift.reduce`](../lean/ResidueBounds.lean)
- [`Ledger.Lift.product`](../lean/ResidueBounds.lean)
- [`Ledger.Lift.sum`](../lean/ResidueBounds.lean)
- [`Ledger.Lift.move`](../lean/ResidueBounds.lean)

**5.7** `ar:exception`

- [`Ledger.Plain.approximation`](../lean/SeriesCut.lean)
- [`Ledger.Plain.combine_primes`](../lean/PrimeMass.lean)
- [`Ledger.Tested.mass`](../lean/PrimeMass.lean)
- [`Ledger.Ride.common_direction`](../lean/CommonWires.lean)
- [`Ledger.Parallel.double`](../lean/ParallelDoubling.lean)
- [`Ledger.Receives.amplify`](../lean/DirectionMass.lean)
- [`Ledger.Mass.insert`](../lean/DirectionMass.lean)
- [`Ledger.Tested.pad_bound`](../lean/PaddedMass.lean)
- [`Ledger.Tested.exceptions`](../lean/ExceptionalPrimes.lean)
- [`Ledger.Tested.available`](../lean/ExceptionalPrimes.lean)

**5.8** `ar:change`

- [`Ledger.Book.pure_free`](../lean/VisibleErrors.lean)
- [`Ledger.Book.card`](../lean/VisibleErrors.lean)
- [`Ledger.Plain.divisible`](../lean/VisibleErrors.lean)
- [`Ledger.Lift.change`](../lean/LedgerComparison.lean)
- [`Ledger.Tight.drop`](../lean/ClosedBounds.lean)
- [`Ledger.Lift.target`](../lean/LedgerComparison.lean)

**5.9** `ar:balance`

- [`Ledger.Incidence.relation`](../lean/SignedSubset.lean)
- [`Ledger.Incidence.adjacent`](../lean/AdjacentLevels.lean)
- [`Ledger.adjacent_sizes`](../lean/FreeLevels.lean)
- [`Ledger.level_logits`](../lean/FreeLevels.lean)
- [`Ledger.balance_exists`](../lean/BalancedMatrices.lean)

**5.10** `ar:convex`

- [`Ledger.Tight.send`](../lean/ThroughEndpoint.lean)
- [`Ledger.Balance.recover`](../lean/RestoreWire.lean)
- [`Ledger.middle_loss`](../lean/MiddleLoss.lean)
- [`Ledger.first_middle`](../lean/OneMovement.lean)
- [`Ledger.Balance.up_bounds`](../lean/EndpointBounds.lean)
- [`Ledger.Balance.down_bounds`](../lean/EndpointBounds.lean)
- [`Ledger.mix_up`](../lean/MixWeights.lean)
- [`Ledger.mix_down`](../lean/MixWeights.lean)
- [`Ledger.FourBound.improve`](../lean/ImproveMotion.lean)
- [`Ledger.Geometric.midway`](../lean/ManyMovements.lean)
- [`Ledger.Tested.qmid`](../lean/RationalMovement.lean)
- [`Ledger.Lift.midpoint`](../lean/LedgerComparison.lean)

**5.11** `ar:bend`

- [`Ledger.Bend.finite_total`](../lean/DifferenceMass.lean)
- [`Ledger.Bend.dyadic`](../lean/DyadicBend.lean)
- [`Ledger.Bend.suitable`](../lean/DyadicBend.lean)
- [`Ledger.Bend.sample`](../lean/LineSample.lean)
- [`Ledger.Bend.reflected`](../lean/TwoOrientations.lean)
- [`Ledger.Bend.orient`](../lean/SelectTilt.lean)
- [`Ledger.Placement.choose`](../lean/FindDrawing.lean)
- [`Ledger.Placement.upper`](../lean/StandingWidth.lean)
- [`Ledger.Placement.cheap`](../lean/StandingWidth.lean)

**5.12** `ar:baseline`

- [`StackUpper.supply`](../lean/BoardStackUpper.lean)
- [`ReadLists.recover`](../lean/BoardReadLists.lean)
- [`ReadLists.flat`](../lean/BoardReadLists.lean)
- [`StackLower.reflection`](../lean/BoardStackLower.lean)
- [`StackLower.bound`](../lean/BoardStackLower.lean)
- [`PacketLeft.independent`](../lean/PacketLeft.lean)
- [`StockBounds.low_old`](../lean/BoardStockBounds.lean)
- [`StockBounds.top`](../lean/BoardStockBounds.lean)
- [`StockBounds.low_identity`](../lean/BoardStockBounds.lean)
- [`StationaryStack.at_step`](../lean/BoardStationaryStack.lean)

**5.13** `ar:letter`

- [`IntegralCombination.exists_coeff`](../lean/IntegralCombination.lean)
- [`IntegralCombination.Coeff.project`](../lean/IntegralCombination.lean)
- [`ProbeLift.integral`](../lean/BoardProbeLift.lean)
- [`MarkedWords.select`](../lean/BoardMarkedWords.lean)
- [`AdjustedProbe.rescale`](../lean/BoardAdjustedProbe.lean)
- [`AdjustedProbe.coarse`](../lean/BoardAdjustedProbe.lean)
- [`WordSizes.high`](../lean/BoardWordSizes.lean)
- [`MarkedLift.bound`](../lean/BoardMarkedLift.lean)
- [`BoundedLetter.bound`](../lean/BoardBoundedLetter.lean)

**5.14** `ar:positions`

- [`DenseOffsets.exists_code`](../lean/DenseOffsets.lean)
- [`DenseOffsets.Code.read`](../lean/DenseOffsets.lean)
- [`RevealPosition.positions`](../lean/BoardRevealPosition.lean)
- [`PositionBonus.compute`](../lean/BoardPositionBonus.lean)
- [`PositionBonus.bonus`](../lean/BoardPositionBonus.lean)
- [`IdealPrice.lower`](../lean/BoardIdealPrice.lean)
- [`LocalStack.obtain_data`](../lean/BoardLocalStack.lean)

**5.15** `ar:exact`

- [`GoodTerms.raw_sum`](../lean/GoodTerms.lean)
- [`GoodTerms.remainder_sum`](../lean/GoodTerms.lean)
- [`GoodTerms.kept`](../lean/GoodTerms.lean)
- [`RestoreIdentity.projected`](../lean/RestoreIdentity.lean)
- [`RestoreIdentity.restore`](../lean/RestoreIdentity.lean)
- [`DecodedAction.decoded`](../lean/BoardDecodedAction.lean)

**5.16** `ar:two`

- [`HybridWords.first`](../lean/HybridWords.lean)
- [`HybridWords.second`](../lean/HybridWords.lean)
- [`HybridWords.horizontal`](../lean/HybridWords.lean)
- [`SymbolCost.symbols`](../lean/SymbolCost.lean)
- [`SymbolCost.vertical`](../lean/SymbolCost.lean)
- [`PacketCosts.across`](../lean/PacketCosts.lean)
- [`PacketCosts.up`](../lean/PacketCosts.lean)
- [`SymbolVolume.column`](../lean/BoardSymbolVolume.lean)

**5.17** `ar:one`

- [`PacketVolume.polynomial`](../lean/BoardPacketVolume.lean)
- [`CornerBound.walk`](../lean/BoardCornerBound.lean)
- [`CornerBound.on_row`](../lean/BoardCornerBound.lean)
- [`CornerBound.on_col`](../lean/BoardCornerBound.lean)
- [`CornerBound.both`](../lean/BoardCornerBound.lean)
- [`ResidualTransfer.bound`](../lean/BoardResidualTransfer.lean)
- [`ErrorCost.bound`](../lean/BoardErrorCost.lean)
- [`DiscrepancyBound.one`](../lean/BoardDiscrepancyBound.lean)

**5.18** `ar:word`

- [`WordAction.apply_test`](../lean/BoardWordAction.lean)
- [`WordAction.bound`](../lean/BoardWordAction.lean)
- [`ErrorSelection.decomp`](../lean/BoardErrorSelection.lean)
- [`ErrorSelection.bound`](../lean/BoardErrorSelection.lean)
- [`WordComparison.bound`](../lean/BoardWordComparison.lean)
- [`WordComparison.compare`](../lean/BoardWordComparison.lean)
- [`TestBalance.covers`](../lean/BoardTestBalance.lean)
- [`TestBalance.exceeds`](../lean/BoardTestBalance.lean)
- [`SinglePacket.collision`](../lean/BoardSinglePacket.lean)
- [`RationalClash.conflict`](../lean/BoardRationalClash.lean)

**5.19** `ar:main`

- [`BaseScale.choose`](../lean/BoardBaseScale.lean)
- [`WordLength.choose`](../lean/WordLength.lean)
- [`ScaleBounds.room`](../lean/BoardScaleBounds.lean)
- [`ScaleBounds.slots`](../lean/BoardScaleBounds.lean)
- [`ScalePressure.cancel`](../lean/BoardScalePressure.lean)
- [`ScalePressure.win`](../lean/BoardScalePressure.lean)
- [`ScalePressure.valid`](../lean/BoardScalePressure.lean)
- [`DirectRows.compare`](../lean/BoardDirectRows.lean)
- [`DirectResults.sparse`](../lean/BoardDirectResults.lean)
- [`DirectResults.short_lists`](../lean/BoardDirectResults.lean)

**Support** `ch:ar`

- [`Ledger.Source`](../lean/PlaneSource.lean)
- [`Ledger.Book`](../lean/IntegerBook.lean)
- [`Ledger.Tested`](../lean/OneDenominator.lean)
- [`Ledger.Calibrated`](../lean/PlaneSource.lean)
- [`Ledger.Ride`](../lean/WireAllowance.lean)
- [`Ledger.Tight`](../lean/ClosedBounds.lean)
- [`Ledger.Lift`](../lean/ResidueBounds.lean)
- [`Ledger.Walk`](../lean/MovingBoards.lean)
- [`DenseOffsets.exists_code`](../lean/DenseOffsets.lean)

</details>

## Section 6

**Constructing the normed plane and the price**

| Result | Page | Statement | First declaration | All steps |
| --- | ---: | --- | --- | ---: |
| Lemma 6.1 | 50 | [Comparison rules](erdos_szemeredi_sum_product_conjecture.tex#L3954) | [`Ledger.Sim.trans`](../lean/UniformSimulation.lean) | [7](theorems.tsv#L352-L358) |
| Lemma 6.2 | 50 | [Grouping identical letters](erdos_szemeredi_sum_product_conjecture.tex#L3991) | [`Ledger.Word.chunks`](../lean/EqualBatches.lean) | [7](theorems.tsv#L359-L365) |
| Theorem 6.3 | 51 | [Finite separation](erdos_szemeredi_sum_product_conjecture.tex#L4054) | [`Arbiter.Rules.closed`](../lean/OrderedAlternatives.lean) | [9](theorems.tsv#L366-L374) |
| Proposition 6.4 | 52 | [Array prices and wire distances](erdos_szemeredi_sum_product_conjecture.tex#L4143) | [`Ledger.Tariff.diag_width`](../lean/SharedPrice.lean) | [12](theorems.tsv#L375-L386) |
| Lemma 6.5 | 53 | [Compactness from bounded distances](erdos_szemeredi_sum_product_conjecture.tex#L4181) | [`Ledger.Tariff.star`](../lean/WireGeometry.lean) | [5](theorems.tsv#L387-L391) |
| Lemma 6.6 | 53 | [Uniform size for a fixed alphabet](erdos_szemeredi_sum_product_conjecture.tex#L4259) | [`Ledger.Square.built`](../lean/SquareOffers.lean) | [9](theorems.tsv#L392-L400) |
| Theorem 6.7 | 54 | [Strict four-point inequality](erdos_szemeredi_sum_product_conjecture.tex#L4280) | [`Ledger.Menu.Compare.sim`](../lean/ContextRules.lean) | [10](theorems.tsv#L401-L410) |
| Lemma 6.8 | 54 | [Forgetting a site](erdos_szemeredi_sum_product_conjecture.tex#L4336) | [`Ledger.small_side`](../lean/ShorterBundle.lean) | [8](theorems.tsv#L411-L418) |
| Theorem 6.9 | 55 | [Extension to midpoints](erdos_szemeredi_sum_product_conjecture.tex#L4369) | [`Ledger.Request.collect`](../lean/StrictRequests.lean) | [9](theorems.tsv#L419-L427) |
| Lemma 6.10 | 55 | [Joint convexity](erdos_szemeredi_sum_product_conjecture.tex#L4426) | [`Ledger.Tariff.move`](../lean/TariffMovement.lean) | [10](theorems.tsv#L428-L437) |
| Proposition 6.11 | 56 | [Segments](erdos_szemeredi_sum_product_conjecture.tex#L4476) | [`Ledger.Track.halve`](../lean/SegmentHalving.lean) | [8](theorems.tsv#L438-L445) |
| Lemma 6.12 | 56 | [An interior secant bound](erdos_szemeredi_sum_product_conjecture.tex#L4512) | [`Ledger.BadFour.positive`](../lean/FourPointSlack.lean) | [8](theorems.tsv#L446-L453) |
| Proposition 6.13 | 57 | [A plane with prescribed row and column distances](erdos_szemeredi_sum_product_conjecture.tex#L4559) | [`Ledger.Bend.fill`](../lean/SegmentFan.lean) | [13](theorems.tsv#L454-L466) |
| Lemma 6.14 | 58 | [Pointwise minimization](erdos_szemeredi_sum_product_conjecture.tex#L4620) | [`Ledger.ClosedFamily.minimize`](../lean/PointwiseMinimum.lean) | [1](theorems.tsv#L467) |
| Theorem 6.15 | 58 | [A norm and two independent directions](erdos_szemeredi_sum_product_conjecture.tex#L4639) | [`Ledger.Flat.family`](../lean/DoubleDistances.lean) | [13](theorems.tsv#L468-L480) |
| Proposition 6.16 | 58 | [Varying a placement](erdos_szemeredi_sum_product_conjecture.tex#L4676) | [`Ledger.FullFamily.minimize`](../lean/FullFamilyMinimum.lean) | [9](theorems.tsv#L481-L489) |
| Lemma 6.17 | 59 | [Constant coefficients](erdos_szemeredi_sum_product_conjecture.tex#L4709) | [`Ledger.extract`](../lean/RationalNodes.lean) | [6](theorems.tsv#L490-L495) |
| Lemma 6.18 | 59 | [Diminishing increments of width](erdos_szemeredi_sum_product_conjecture.tex#L4735) | [`Ledger.Copy.local_rule`](../lean/OverlapRule.lean) | [10](theorems.tsv#L496-L505) |
| Proposition 6.19 | 60 | [Opposite triangles](erdos_szemeredi_sum_product_conjecture.tex#L4779) | [`Ledger.Isometric.slide_width`](../lean/WidthAlongSegment.lean) | [5](theorems.tsv#L506-L510) |
| Theorem 6.20 | 60 | [Existence of the price](erdos_szemeredi_sum_product_conjecture.tex#L4799) | [`Ledger.nonTree_independent`](../lean/NoCrossingBridge.lean) | [7](theorems.tsv#L511-L517) |

<details>
<summary>All declarations for Section 6</summary>

**6.1** `nb:orders`

- [`Ledger.Sim.trans`](../lean/UniformSimulation.lean)
- [`Ledger.Menu.Refines.compare`](../lean/ContextRules.lean)
- [`Ledger.Menu.Compare.send`](../lean/ContextRules.lean)
- [`Ledger.Menu.Compare.sim`](../lean/ContextRules.lean)
- [`Ledger.Menu.rules`](../lean/ContextRules.lean)
- [`Ledger.Menu.compare_one`](../lean/ContextRules.lean)
- [`Ledger.Menu.compare_cap`](../lean/BinaryResources.lean)

**6.2** `nb:batches`

- [`Ledger.Word.chunks`](../lean/EqualBatches.lean)
- [`Ledger.Valid.raised`](../lean/UniformPowerLetters.lean)
- [`Ledger.Combo.given`](../lean/ExpansionWords.lean)
- [`Ledger.Batches.of_pieces`](../lean/ExpansionBatching.lean)
- [`Ledger.Sim.of_batches`](../lean/RestoringShortWords.lean)
- [`Ledger.Menu.compare_blocks`](../lean/ComparisonFromPrices.lean)
- [`Ledger.Menu.compare_expansions`](../lean/ComparisonFromPrices.lean)

**6.3** `nb:sep`

- [`Arbiter.Rules.closed`](../lean/OrderedAlternatives.lean)
- [`Arbiter.Rules.sign`](../lean/TwoSigns.lean)
- [`Arbiter.Rules.absorb`](../lean/TwoSigns.lean)
- [`Arbiter.linearly_extend`](../lean/CompleteAlternative.lean)
- [`Arbiter.Ordered.price`](../lean/PriceCalibration.lean)
- [`Arbiter.separate`](../lean/OneUnitLoss.lean)
- [`Arbiter.release`](../lean/OneUnitLoss.lean)
- [`Ledger.Menu.compare_of_prices`](../lean/ComparisonFromPrices.lean)
- [`Arbiter.compact_spectrum`](../lean/PriceSpace.lean)

**6.4** `nb:sum`

- [`Ledger.Tariff.diag_width`](../lean/SharedPrice.lean)
- [`Ledger.Tariff.width_mono`](../lean/SharedPrice.lean)
- [`Ledger.Tariff.attach`](../lean/AdditionalEndpoint.lean)
- [`Ledger.Tariff.gap_triangle`](../lean/WireGeometry.lean)
- [`Ledger.Tariff.scalar`](../lean/IntegralTariff.lean)
- [`Ledger.Tariff.contract`](../lean/IntegralTariff.lean)
- [`Ledger.Tariff.product`](../lean/IntegralTariff.lean)
- [`Ledger.sliceBuilt`](../lean/SharedClassSum.lean)
- [`Ledger.sum_expansion`](../lean/SumComparison.lean)
- [`Ledger.sum_compare`](../lean/SumComparison.lean)
- [`Ledger.Tariff.total`](../lean/PriceOfSum.lean)
- [`Ledger.Tariff.book_equal`](../lean/BookFromTariff.lean)

**6.5** `nb:limit`

- [`Ledger.Tariff.star`](../lean/WireGeometry.lean)
- [`Ledger.Limited.menu`](../lean/LimitedPrices.lean)
- [`Ledger.limit_tariff`](../lean/LimitedPrices.lean)
- [`Ledger.Limited.select`](../lean/SelectPriceLimit.lean)
- [`Ledger.Approaches.preserves`](../lean/SelectPriceLimit.lean)

**6.6** `nb:net`

- [`Ledger.Square.built`](../lean/SquareOffers.lean)
- [`Ledger.Square.sources`](../lean/SquareOffers.lean)
- [`Ledger.Square.factors`](../lean/SquareFactors.lean)
- [`Ledger.Square.rational`](../lean/RationalNetworks.lean)
- [`Ledger.Square.from_supply`](../lean/SquareRestrictions.lean)
- [`Ledger.Square.certificate`](../lean/DictionaryNetworks.lean)
- [`Ledger.Square.Has.prod`](../lean/SquareProducts.lean)
- [`Ledger.Square.outputs`](../lean/WordNetworks.lean)
- [`Ledger.Square.network`](../lean/DictionaryNetworks.lean)

**6.7** `nb:strict`

- [`Ledger.Menu.Compare.sim`](../lean/ContextRules.lean)
- [`Ledger.Square.simulated`](../lean/SquareSimulation.lean)
- [`Ledger.Square.offered`](../lean/SquareSimulation.lean)
- [`Ledger.Square.rate`](../lean/NetworkReading.lean)
- [`Dyad.cleared_coefficient`](../lean/CoefficientRounding.lean)
- [`Ledger.Square.reading`](../lean/NetworkReading.lean)
- [`Ledger.Square.crossing`](../lean/CrossingReduction.lean)
- [`Ledger.Square.Bridge.rule`](../lean/NoCrossingBridge.lean)
- [`Ledger.noCrossing_implies_nonTree`](../lean/NoCrossingBridge.lean)
- [`Ledger.nonTree_independent`](../lean/NoCrossingBridge.lean)

**6.8** `nb:descend`

- [`Ledger.small_side`](../lean/ShorterBundle.lean)
- [`Ledger.Covers.mul`](../lean/CoveredAlternatives.lean)
- [`Ledger.Covers.alt`](../lean/CoveredAlternatives.lean)
- [`Ledger.Covers.get`](../lean/CoveredAlternatives.lean)
- [`Ledger.Word.filter_supported`](../lean/DescentOfSimulation.lean)
- [`Ledger.Sim.descend`](../lean/DescentOfSimulation.lean)
- [`Ledger.Covers.forward`](../lean/CutAtMidpoint.lean)
- [`Ledger.Covers.descend`](../lean/CutAtMidpoint.lean)

**6.9** `nb:mids`

- [`Ledger.Request.collect`](../lean/StrictRequests.lean)
- [`Ledger.Request.obtain_price`](../lean/MidpointConstraints.lean)
- [`Ledger.Observes.bound`](../lean/MidpointConstraints.lean)
- [`Ledger.Observes.exact_cost`](../lean/MidpointConstraints.lean)
- [`Ledger.Observes.positive`](../lean/MidpointRescaling.lean)
- [`Ledger.Observes.normalize`](../lean/MidpointRescaling.lean)
- [`Ledger.Tariff.midpoint`](../lean/PreservedMidpoint.lean)
- [`Ledger.Tariff.extend_mid`](../lean/OneMoreSite.lean)
- [`Ledger.Tariff.many_mids`](../lean/AdjoinFamily.lean)

**6.10** `nb:joint`

- [`Ledger.Tariff.move`](../lean/TariffMovement.lean)
- [`Ledger.Tariff.zero_moves`](../lean/TariffMovement.lean)
- [`Ledger.single_mid`](../lean/OneMidpointMove.lean)
- [`Ledger.FourMetric.improve`](../lean/PseudometricImprovement.lean)
- [`Ledger.Tariff.midway`](../lean/JointInterpolation.lean)
- [`Ledger.Tight.no_rate`](../lean/ZeroPenalty.lean)
- [`Ledger.Tariff.express`](../lean/BoardCoordinates.lean)
- [`Ledger.Tariff.cost_mid`](../lean/SimultaneousDisplacement.lean)
- [`Ledger.Tariff.menu_mid`](../lean/JointGap.lean)
- [`Ledger.Tariff.Mid.joint`](../lean/JointGap.lean)

**6.11** `nb:segments`

- [`Ledger.Track.halve`](../lean/SegmentHalving.lean)
- [`Ledger.Tariff.grids`](../lean/DyadicSegments.lean)
- [`Ledger.Approaches.arc`](../lean/FullSegments.lean)
- [`Ledger.Tariff.segments`](../lean/FullSegments.lean)
- [`Ledger.Track.distance`](../lean/LengthsOnSegments.lean)
- [`Ledger.Track.middle`](../lean/LengthsOnSegments.lean)
- [`Ledger.Track.joint`](../lean/ConvexDistance.lean)
- [`Ledger.Track.chord`](../lean/ConvexDistance.lean)

**6.12** `nb:slope`

- [`Ledger.BadFour.positive`](../lean/FourPointSlack.lean)
- [`Ledger.Track.arm`](../lean/FourPointSlack.lean)
- [`Ledger.BadFour.bent`](../lean/ThirdVertex.lean)
- [`Ledger.NonTree.bend`](../lean/ThirdVertex.lean)
- [`Ledger.Interior.height`](../lean/ThirdVertex.lean)
- [`Ledger.Interior.slope`](../lean/StrictSecants.lean)
- [`Ledger.GoodSlope.persist`](../lean/SegmentFan.lean)
- [`Ledger.GoodSlope.diff`](../lean/StrictSecants.lean)

**6.13** `nb:flat`

- [`Ledger.Bend.fill`](../lean/SegmentFan.lean)
- [`Ledger.Fan.speed_limit`](../lean/RescaledFan.lean)
- [`Ledger.Fan.rise`](../lean/ZoomLengths.lean)
- [`Ledger.Fan.ground`](../lean/ZoomLengths.lean)
- [`Ledger.Fan.across`](../lean/ZoomLengths.lean)
- [`Ledger.Fan.transverse`](../lean/ZoomSeparation.lean)
- [`Ledger.Fan.limit`](../lean/HalfPlaneLimit.lean)
- [`Ledger.HalfPlane.increasing`](../lean/RayDeficit.lean)
- [`Ledger.HalfPlane.bounded`](../lean/RayDeficit.lean)
- [`Ledger.HalfPlane.closes`](../lean/HorizontalShifts.lean)
- [`Ledger.HalfPlane.flatten`](../lean/StraightRows.lean)
- [`Ledger.HalfPlane.extend`](../lean/FullPlane.lean)
- [`Ledger.Flat.translate`](../lean/ParallelShifts.lean)

**6.14** `nb:min`

- [`Ledger.ClosedFamily.minimize`](../lean/PointwiseMinimum.lean)

**6.15** `nb:norm`

- [`Ledger.Flat.family`](../lean/DoubleDistances.lean)
- [`Ledger.Flat.doubled`](../lean/DoubleDistances.lean)
- [`Ledger.Flat.shorter`](../lean/DoubleDistances.lean)
- [`Ledger.Flat.balance`](../lean/BalancedDistances.lean)
- [`Ledger.Balanced.middle`](../lean/BalancedDistances.lean)
- [`Ledger.Balanced.segment`](../lean/GapHomogeneity.lean)
- [`Ledger.Balanced.piece`](../lean/GapHomogeneity.lean)
- [`Ledger.Balanced.rescale`](../lean/PlaneNorm.lean)
- [`Ledger.Flat.separation`](../lean/SeparatedAxes.lean)
- [`Ledger.Flat.definite`](../lean/SeparatedAxes.lean)
- [`Ledger.Flat.offset`](../lean/SeparatedAxes.lean)
- [`Ledger.NonTree.balanced`](../lean/PlaneNorm.lean)
- [`Ledger.NonTree.plane`](../lean/InducedPlane.lean)

**6.16** `nb:subadd`

- [`Ledger.FullFamily.minimize`](../lean/FullFamilyMinimum.lean)
- [`Ledger.Isometric.minimize`](../lean/LeastPrices.lean)
- [`Ledger.Isometric.translate`](../lean/MovingPlacements.lean)
- [`Ledger.Isometric.geometric`](../lean/BoardIsometry.lean)
- [`Ledger.Isometric.interpolate`](../lean/PriceInterpolation.lean)
- [`Ledger.Least.down`](../lean/PriceInterpolation.lean)
- [`Ledger.Least.scale`](../lean/PriceHomogeneity.lean)
- [`Ledger.Least.subadd`](../lean/PriceHomogeneity.lean)
- [`Ledger.Least.sum_width`](../lean/SumOfPositions.lean)

**6.17** `nb:initial`

- [`Ledger.extract`](../lean/RationalNodes.lean)
- [`Ledger.extract_int`](../lean/RationalNodes.lean)
- [`Ledger.Degenerates.pieces`](../lean/DegenerationBound.lean)
- [`Ledger.Degenerates.le`](../lean/DegenerationBound.lean)
- [`Ledger.Board.LocalWeight.filter`](../lean/EqualityFilter.lean)
- [`Ledger.Board.Res.weight`](../lean/EqualityFilter.lean)

**6.18** `nb:inc`

- [`Ledger.Copy.local_rule`](../lean/OverlapRule.lean)
- [`Ledger.Copy.score`](../lean/CopyingPenalty.lean)
- [`Ledger.Copy.variance_eq`](../lean/CopyingPenalty.lean)
- [`Ledger.Copy.exact_face`](../lean/CopyingFace.lean)
- [`Ledger.Copy.filter`](../lean/CopyingFilter.lean)
- [`Ledger.Copy.first`](../lean/CopiedCoefficient.lean)
- [`Ledger.Copy.evaluate`](../lean/CommonCopy.lean)
- [`Ledger.Copy.remove_overhead`](../lean/AlphabetOverhead.lean)
- [`Ledger.Tariff.increment`](../lean/SubmodularWidth.lean)
- [`Ledger.Increment.union`](../lean/WidthIncrements.lean)

**6.19** `nb:opp`

- [`Ledger.Isometric.slide_width`](../lean/WidthAlongSegment.lean)
- [`Ledger.Isometric.chain`](../lean/WidthAlongSegment.lean)
- [`Ledger.Isometric.add_segment`](../lean/WidthAlongSegment.lean)
- [`Ledger.corners.sums`](../lean/OppositeTriangles.lean)
- [`Ledger.Least.opposite`](../lean/OppositeTriangles.lean)

**6.20** `nb:source`

- [`Ledger.nonTree_independent`](../lean/NoCrossingBridge.lean)
- [`Ledger.NonTree.plane`](../lean/InducedPlane.lean)
- [`Ledger.Isometric.minimize`](../lean/LeastPrices.lean)
- [`Ledger.real_test_independent`](../lean/RealTestProof.lean)
- [`Ledger.Least.calibrated`](../lean/GeometricReduction.lean)
- [`Ledger.NonTree.source`](../lean/GeometricReduction.lean)
- [`source_independent`](../lean/IndependentSource.lean)

**Support** `ch:nb`

- [`Ledger.Valid`](../lean/BlockWords.lean)
- [`Ledger.Word`](../lean/BlockWords.lean)
- [`Ledger.Outputs`](../lean/BlockOutput.lean)
- [`Ledger.Sim`](../lean/UniformSimulation.lean)
- [`Ledger.Menu.Compare`](../lean/ContextRules.lean)
- [`Ledger.Tariff`](../lean/HomogeneousPrices.lean)
- [`Ledger.Menu.Pieces`](../lean/ExpansionCost.lean)
- [`Ledger.Least`](../lean/LeastPrices.lean)
- [`Ledger.Degenerates`](../lean/DegenerationBound.lean)
- [`Ledger.Copy.copy`](../lean/CommonCopy.lean)

</details>

## Section 7

**Real approximation of integral tensors**

| Result | Page | Statement | First declaration | All steps |
| --- | ---: | --- | --- | ---: |
| Theorem 7.1 | 60 | [Real approximation](erdos_szemeredi_sum_product_conjecture.tex#L4830) | [`Ledger.TraceTransfer.test`](../lean/RealReduction.lean) | [2](theorems.tsv#L528-L529) |
| Lemma 7.2 | 61 | [A fixed integral identity](erdos_szemeredi_sum_product_conjecture.tex#L4867) | [`Ledger.create_split`](../lean/KeyDecomposition.lean) | [4](theorems.tsv#L530-L533) |
| Lemma 7.3 | 61 | [Grading by multiplicity](erdos_szemeredi_sum_product_conjecture.tex#L4919) | [`Ledger.Fork.assemble`](../lean/GradeByCount.lean) | [12](theorems.tsv#L534-L545) |
| Lemma 7.4 | 62 | [Finite tests and signed deficits](erdos_szemeredi_sum_product_conjecture.tex#L4972) | [`Ledger.Least.finite_tests`](../lean/MinimalityTests.lean) | [2](theorems.tsv#L546-L547) |
| Proposition 7.5 | 62 | [Summation of the rounded tests](erdos_szemeredi_sum_product_conjecture.tex#L5007) | [`Ledger.Tariff.motion`](../lean/PriceContinuity.lean) | [8](theorems.tsv#L548-L555) |
| Lemma 7.6 | 63 | [Symmetric simultaneous means](erdos_szemeredi_sum_product_conjecture.tex#L5075) | [`Ledger.Bary.first`](../lean/BinaryMeans.lean) | [10](theorems.tsv#L556-L565) |
| Lemma 7.7 | 64 | [Comparison of short and long steps](erdos_szemeredi_sum_product_conjecture.tex#L5133) | [`Ledger.overlap`](../lean/EmpiricalCoupling.lean) | [8](theorems.tsv#L566-L573) |
| Proposition 7.8 | 65 | [A lower bound on a square of side proportional to the step](erdos_szemeredi_sum_product_conjecture.tex#L5185) | [`Ledger.Smooth.Net.wide`](../lean/CoarseChart.lean) | [8](theorems.tsv#L574-L581) |
| Lemma 7.9 | 65 | [Coarse and fine samples](erdos_szemeredi_sum_product_conjecture.tex#L5248) | [`Ledger.Least.line_width`](../lean/PanelWidth.lean) | [6](theorems.tsv#L582-L587) |
| Proposition 7.10 | 66 | [Bounds for the two placements](erdos_szemeredi_sum_product_conjecture.tex#L5300) | [`Ledger.Smooth.layout`](../lean/FixedLayout.lean) | [13](theorems.tsv#L588-L600) |
| Lemma 7.11 | 67 | [Separation independent of the grid scale](erdos_szemeredi_sum_product_conjecture.tex#L5387) | [`Ledger.finite_window`](../lean/PriceWindow.lean) | [6](theorems.tsv#L601-L606) |
| Proposition 7.12 | 68 | [Comparison on the enlarged set of sites](erdos_szemeredi_sum_product_conjecture.tex#L5457) | [`Ledger.Menu.all_tariffs`](../lean/AmplifierComparison.lean) | [9](theorems.tsv#L607-L615) |
| Theorem 7.13 | 69 | [Trace comparison](erdos_szemeredi_sum_product_conjecture.tex#L5520) | [`Ledger.trace_transfer`](../lean/TraceComparison.lean) | [1](theorems.tsv#L616) |
| Proposition 7.14 | 69 | [Removing the extra sites](erdos_szemeredi_sum_product_conjecture.tex#L5536) | [`Ledger.group_raise`](../lean/ExtraSupply.lean) | [9](theorems.tsv#L617-L625) |
| Lemma 7.15 | 70 | [An integral trace and an asymmetric rounding bound](erdos_szemeredi_sum_product_conjecture.tex#L5603) | [`Ledger.Lift.root_exists`](../lean/SmallRoot.lean) | [12](theorems.tsv#L626-L637) |
| Lemma 7.16 | 70 | [Simultaneous control of rows](erdos_szemeredi_sum_product_conjecture.tex#L5656) | [`Ledger.Lift.Errors.round`](../lean/RoundedEntry.lean) | [7](theorems.tsv#L638-L644) |
| Corollary 7.17 | 71 | [A rounded local kernel](erdos_szemeredi_sum_product_conjecture.tex#L5690) | [`Ledger.Lift.Errors.rows`](../lean/RowEnergy.lean) | [5](theorems.tsv#L645-L649) |
| Lemma 7.18 | 71 | [Grouping words of nonnegative grade](erdos_szemeredi_sum_product_conjecture.tex#L5741) | [`Ledger.Counts.vector`](../lean/GradeCounters.lean) | [8](theorems.tsv#L650-L657) |
| Lemma 7.19 | 72 | [A common kernel for repeated letters](erdos_szemeredi_sum_product_conjecture.tex#L5778) | [`Ledger.Lift.integer_factors`](../lean/IntegerFactors.lean) | [7](theorems.tsv#L658-L664) |
| Proposition 7.20 | 73 | [A uniform trace representation](erdos_szemeredi_sum_product_conjecture.tex#L5842) | [`Ledger.Lift.Below.price`](../lean/PriceDescent.lean) | [14](theorems.tsv#L665-L678) |
| Proposition 7.21 | 74 | [Taking the trace and removing negative grades](erdos_szemeredi_sum_product_conjecture.tex#L5936) | [`Ledger.Lift.Multiple.trace`](../lean/TraceDivisibility.lean) | [9](theorems.tsv#L679-L687) |

<details>
<summary>All declarations for Section 7</summary>

**7.1** `hg:main`

- [`Ledger.TraceTransfer.test`](../lean/RealReduction.lean)
- [`Ledger.real_test_independent`](../lean/RealTestProof.lean)

**7.2** `hg:fork`

- [`Ledger.create_split`](../lean/KeyDecomposition.lean)
- [`Ledger.many_splits`](../lean/ManyDecompositions.lean)
- [`Ledger.Split.fork`](../lean/EvenFork.lean)
- [`Ledger.failed_test`](../lean/PriceSplit.lean)

**7.3** `hg:layers`

- [`Ledger.Fork.assemble`](../lean/GradeByCount.lean)
- [`Ledger.Fork.part_cost`](../lean/GradeByCount.lean)
- [`Ledger.Fork.part_size`](../lean/GradeByCount.lean)
- [`Ledger.Fork.read_of_probes`](../lean/LayerProbes.lean)
- [`Ledger.Fork.free`](../lean/LayerProbes.lean)
- [`Ledger.Fork.shred`](../lean/LayerProbes.lean)
- [`Ledger.Shred.send`](../lean/LayerTransfers.lean)
- [`Ledger.Shred.mul`](../lean/LayerPowers.lean)
- [`Ledger.Shred.power`](../lean/LayerPowers.lean)
- [`Ledger.Shred.prod`](../lean/LayerPowers.lean)
- [`Ledger.Shred.flagged`](../lean/LayerSize.lean)
- [`Ledger.Shred.of_power`](../lean/MenuLayers.lean)

**7.4** `hg:deficits`

- [`Ledger.Least.finite_tests`](../lean/MinimalityTests.lean)
- [`Ledger.Least.deficits`](../lean/LinearDeficits.lean)

**7.5** `hg:lattice`

- [`Ledger.Tariff.motion`](../lean/PriceContinuity.lean)
- [`Ledger.Smooth.fine`](../lean/LatticeModels.lean)
- [`Ledger.Smooth.rounded_tests`](../lean/RoundedTests.lean)
- [`Ledger.Smooth.first`](../lean/LatticeSweeps.lean)
- [`Ledger.Smooth.potential`](../lean/BoundedPotential.lean)
- [`Ledger.Smooth.drift`](../lean/BoundaryDrift.lean)
- [`Ledger.Smooth.accumulation`](../lean/TotalDeficit.lean)
- [`Ledger.Smooth.net`](../lean/FiniteLatticeTests.lean)

**7.6** `hg:means`

- [`Ledger.Bary.first`](../lean/BinaryMeans.lean)
- [`Ledger.Bary.second`](../lean/BinaryMeans.lean)
- [`Ledger.Bary.pair`](../lean/PriceMeans.lean)
- [`Ledger.Bary.matched`](../lean/PriceMeans.lean)
- [`Ledger.Omit.total`](../lean/OmitSlots.lean)
- [`Ledger.Average.shrink`](../lean/ContractingMeans.lean)
- [`Ledger.Average.update`](../lean/MeanFamilies.lean)
- [`Ledger.Average.repeated`](../lean/MeanFamilies.lean)
- [`Ledger.Average.advance`](../lean/SymmetricMeans.lean)
- [`Ledger.Tariff.means`](../lean/SymmetricMeans.lean)

**7.7** `hg:jump`

- [`Ledger.overlap`](../lean/EmpiricalCoupling.lean)
- [`Ledger.dual_match`](../lean/EmpiricalCoupling.lean)
- [`Ledger.Smooth.second`](../lean/SecondDifferences.lean)
- [`Ledger.Smooth.long_step`](../lean/DiscreteDifferences.lean)
- [`Ledger.Smooth.discrepancy`](../lean/LongStepCoupling.lean)
- [`Ledger.Smooth.couple`](../lean/LongStepCoupling.lean)
- [`Ledger.Smooth.trial_bound`](../lean/JumpJensen.lean)
- [`Ledger.Smooth.transfer`](../lean/UniformSmoothing.lean)

**7.8** `hg:amp`

- [`Ledger.Smooth.Net.wide`](../lean/CoarseChart.lean)
- [`Ledger.Smooth.Net.Chart.moves`](../lean/TestDisplacements.lean)
- [`Ledger.Smooth.Net.Chart.shift`](../lean/TestDisplacements.lean)
- [`Ledger.Smooth.Net.Chart.fine_cost`](../lean/GridPlacement.lean)
- [`Ledger.Smooth.Net.Chart.tightened`](../lean/AnchoredCost.lean)
- [`Ledger.Smooth.average`](../lean/BoxTranslation.lean)
- [`Ledger.Smooth.Net.Chart.lower`](../lean/AnchoredCost.lean)
- [`Ledger.Smooth.Net.choose_side`](../lean/AmplificationBox.lean)

**7.9** `hg:panels`

- [`Ledger.Least.line_width`](../lean/PanelWidth.lean)
- [`Ledger.Least.rectangle_width`](../lean/PanelWidth.lean)
- [`Ledger.Stage.coordinates`](../lean/CompactPlane.lean)
- [`Ledger.Stage.small_panel`](../lean/CompactPlane.lean)
- [`Ledger.Stage.samples`](../lean/PlaneSamples.lean)
- [`Ledger.Stage.panels`](../lean/AnchorPanels.lean)

**7.10** `hg:anchor`

- [`Ledger.Smooth.layout`](../lean/FixedLayout.lean)
- [`Ledger.Smooth.Layout.nearby`](../lean/FixedLayout.lean)
- [`Ledger.Smooth.Net.Placed.metric`](../lean/ApproximateLocations.lean)
- [`Ledger.Smooth.Net.Placed.chart`](../lean/SampledChart.lean)
- [`Ledger.Smooth.Layout.forced`](../lean/CoarseAnchors.lean)
- [`Ledger.Smooth.Layout.close_hidden`](../lean/AnchorBudget.lean)
- [`Ledger.Smooth.Layout.total`](../lean/AnchorBudget.lean)
- [`Ledger.Smooth.Layout.pick_in`](../lean/PanelSamples.lean)
- [`Ledger.Smooth.Layout.sample_chart`](../lean/CoarseAnchors.lean)
- [`Ledger.Smooth.Layout.upper`](../lean/FineAnchors.lean)
- [`Ledger.Smooth.Layout.collapse_tether`](../lean/TetherExtensions.lean)
- [`Ledger.Smooth.Layout.sampled_tether`](../lean/TetherExtensions.lean)
- [`Ledger.Smooth.Layout.extend`](../lean/PlacedExtension.lean)

**7.11** `hg:separate`

- [`Ledger.finite_window`](../lean/PriceWindow.lean)
- [`Ledger.penalty_one`](../lean/PricePenalty.lean)
- [`Ledger.penalty`](../lean/PriceWindowPenalty.lean)
- [`Ledger.choose_rates`](../lean/PriceWindowPenalty.lean)
- [`Ledger.make_gate`](../lean/PriceSeparationGate.lean)
- [`Ledger.Smooth.Layout.choose_gate`](../lean/AmplifierChoice.lean)

**7.12** `hg:supply`

- [`Ledger.Menu.all_tariffs`](../lean/AmplifierComparison.lean)
- [`Ledger.Smooth.Layout.field_lower`](../lean/AmplifierComparison.lean)
- [`Ledger.Smooth.Layout.comparison`](../lean/AmplifierComparison.lean)
- [`Ledger.Smooth.Layout.far`](../lean/FoldedOffer.lean)
- [`Ledger.Smooth.Layout.near`](../lean/OfferedRates.lean)
- [`Ledger.Smooth.Layout.supply_offer`](../lean/OfferedRates.lean)
- [`Ledger.Smooth.Layout.cells_shred`](../lean/GridLetters.lean)
- [`Ledger.Smooth.Layout.tether_shred`](../lean/GridLetters.lean)
- [`Ledger.Smooth.Layout.supply_backed`](../lean/GridSupply.lean)

**7.13** `hg:transfer`

- [`Ledger.trace_transfer`](../lean/TraceComparison.lean)

**7.14** `hg:force`

- [`Ledger.group_raise`](../lean/ExtraSupply.lean)
- [`Ledger.extra_compare`](../lean/ExtraSupply.lean)
- [`Ledger.Backed.extra_run`](../lean/ExtraSupply.lean)
- [`Ledger.extra_cost`](../lean/ExtraCost.lean)
- [`Ledger.Smooth.Layout.room`](../lean/GridMargins.lean)
- [`Ledger.Menu.Compare.everywhere`](../lean/GeneralSimulation.lean)
- [`Ledger.Prepared.finish`](../lean/OnePrecision.lean)
- [`Ledger.TraceTransfer.batch`](../lean/TraceTransfer.lean)
- [`Ledger.Smooth.Layout.forcing`](../lean/ForcedGrid.lean)

**7.15** `hg:ring`

- [`Ledger.Lift.root_exists`](../lean/SmallRoot.lean)
- [`Ledger.Lift.distinct`](../lean/RootBounds.lean)
- [`Ledger.Lift.nonzero`](../lean/RootBounds.lean)
- [`Ledger.Lift.tiny`](../lean/RootBounds.lean)
- [`Ledger.Lift.size`](../lean/RootBounds.lean)
- [`Ledger.Lift.integral`](../lean/TraceRing.lean)
- [`Ledger.Lift.highest`](../lean/RootEquation.lean)
- [`Ledger.Lift.pt_mem`](../lean/RootOperator.lean)
- [`Ledger.Lift.basis_mem`](../lean/RootOperator.lean)
- [`Ledger.Lift.directed`](../lean/DirectedRounding.lean)
- [`Ledger.Lift.rate_points`](../lean/PowerSeparation.lean)
- [`Ledger.Lift.shifts`](../lean/ShiftBudget.lean)

**7.16** `hg:rows`

- [`Ledger.Lift.Errors.round`](../lean/RoundedEntry.lean)
- [`Ledger.Lift.Errors.row`](../lean/RoundedEntry.lean)
- [`Ledger.Lift.Errors.family`](../lean/RoundedFamily.lean)
- [`Ledger.Lift.Separates.split`](../lean/RowSplitting.lean)
- [`Ledger.Lift.splits_energy`](../lean/RowSplitting.lean)
- [`Ledger.Lift.add_form`](../lean/RowAssembly.lean)
- [`Ledger.Lift.Errors.maps`](../lean/RoundedMaps.lean)

**7.17** `hg:local`

- [`Ledger.Lift.Errors.rows`](../lean/RowEnergy.lean)
- [`Ledger.Lift.Errors.localMap`](../lean/LocalRounding.lean)
- [`Ledger.Lift.prod_error`](../lean/ProductError.lean)
- [`Ledger.Lift.map_bound`](../lean/MapError.lean)
- [`Ledger.Lift.map_close`](../lean/MapError.lean)

**7.18** `hg:pay`

- [`Ledger.Counts.vector`](../lean/GradeCounters.lean)
- [`Ledger.Counts.price`](../lean/PositiveCounts.lean)
- [`Ledger.finite_balanced`](../lean/GradeGrouping.lean)
- [`Ledger.Rated.group`](../lean/GradeGrouping.lean)
- [`Ledger.sim_of_prices`](../lean/UnitCosts.lean)
- [`Ledger.Affordable.level`](../lean/UnitCosts.lean)
- [`Ledger.Prepared.restore`](../lean/UnitBatches.lean)
- [`Ledger.Affordable.prepared`](../lean/UnitBatches.lean)

**7.19** `hg:repeat`

- [`Ledger.Lift.integer_factors`](../lean/IntegerFactors.lean)
- [`Ledger.Lift.visible_map`](../lean/VisibleMap.lean)
- [`Ledger.Lift.repeat_eq`](../lean/PowerMap.lean)
- [`Ledger.Lift.fixed_costs`](../lean/FixedCosts.lean)
- [`Ledger.Lift.divisible_pow`](../lean/IntegralMaps.lean)
- [`Ledger.Lift.available_plenty`](../lean/RepeatedLetter.lean)
- [`Ledger.Lift.ready`](../lean/UniformLetters.lean)

**7.20** `hg:branches`

- [`Ledger.Lift.Below.price`](../lean/PriceDescent.lean)
- [`Ledger.Lift.Below.expand`](../lean/ContractedGrade.lean)
- [`Ledger.Lift.Kernels.lifted`](../lean/KernelCounting.lean)
- [`Ledger.Lift.Slice.expand`](../lean/SliceExpansion.lean)
- [`Ledger.Lift.Slice.round`](../lean/SliceRounding.lean)
- [`Ledger.Lift.Slice.branch`](../lean/SliceBranch.lean)
- [`Ledger.Lift.Block.primary`](../lean/PrimaryControl.lean)
- [`Ledger.Lift.Block.long`](../lean/LongBlock.lean)
- [`Ledger.Lift.Block.short`](../lean/ShortBlock.lean)
- [`Ledger.Lift.Model.join`](../lean/TraceWords.lean)
- [`Ledger.Lift.Plenty.repeated`](../lean/LetterEstimates.lean)
- [`Ledger.Lift.Uniform.long`](../lean/UniformLists.lean)
- [`Ledger.Lift.Uniform.short`](../lean/UniformLists.lean)
- [`Ledger.Lift.Ready.full`](../lean/CommonTrace.lean)

**7.21** `hg:prune`

- [`Ledger.Lift.Multiple.trace`](../lean/TraceDivisibility.lean)
- [`Ledger.Lift.Spectrum.fit`](../lean/PruneGrades.lean)
- [`Ledger.Lift.Branch.secondary`](../lean/SecondaryFits.lean)
- [`Ledger.Lift.Branch.principal`](../lean/PrincipalFits.lean)
- [`Ledger.Lift.Adequate.drop`](../lean/BranchPruning.lean)
- [`Ledger.Lift.Branch.fit`](../lean/BranchPruning.lean)
- [`Ledger.Lift.Errors.scalar`](../lean/ScalarLift.lean)
- [`Ledger.Lift.Model.fit`](../lean/ScalarLift.lean)
- [`Ledger.Lift.Ready.refit`](../lean/WordFits.lean)

**Support** `ch:hg`

- [`Ledger.Layer`](../lean/PriceLayers.lean)
- [`Ledger.Shred`](../lean/PriceLayers.lean)
- [`Ledger.Stretch`](../lean/SupplyBudgets.lean)
- [`Ledger.Backed`](../lean/SupplyBudgets.lean)
- [`Ledger.Lift.first_comparison`](../lean/FirstComparison.lean)
- [`Ledger.Lift.Fit.round`](../lean/FinalRounding.lean)
- [`Ledger.Lift.Refit.apply`](../lean/RefineSimulation.lean)
- [`Ledger.Lift.use_affordable`](../lean/UseAffordable.lean)

</details>

## Section 8

**The modular crossing obstruction**

| Result | Page | Statement | First declaration | All steps |
| --- | ---: | --- | --- | ---: |
| Theorem 8.1 | 76 | [Crossing obstruction](erdos_szemeredi_sum_product_conjecture.tex#L6079) | [`SumProductProof.no_crossing`](../lean/CrossingProof/NoCrossing.lean) | [1](theorems.tsv#L696) |
| Theorem 8.2 | 76 | [Bounded replacement](erdos_szemeredi_sum_product_conjecture.tex#L6146) | [`SumProductProof.Patch.initial`](../lean/CrossingProof/PlaceGraph.lean) | [5](theorems.tsv#L697-L701) |
| Lemma 8.3 | 77 | [Signed spans and ordered trees](erdos_szemeredi_sum_product_conjecture.tex#L6169) | [`SumProductProof.Patch.max_rows`](../lean/CrossingProof/ShortSpans.lean) | [10](theorems.tsv#L702-L711) |
| Lemma 8.4 | 78 | [Uncrossed large bundles](erdos_szemeredi_sum_product_conjecture.tex#L6239) | [`SumProductProof.Patch.Web.rect`](../lean/CrossingProof/CutIndex.lean) | [8](theorems.tsv#L712-L719) |
| Lemma 8.5 | 78 | [Decreasing the crossing energy](erdos_szemeredi_sum_product_conjecture.tex#L6278) | [`SumProductProof.Patch.energy_le`](../lean/CrossingProof/ChordTable.lean) | [7](theorems.tsv#L720-L726) |
| Lemma 8.6 | 80 | [Boundary order and the edge bound for minors](erdos_szemeredi_sum_product_conjecture.tex#L6401) | [`SumProductProof.Map.order_boundary`](../lean/CrossingProof/RouteBoundary.lean) | [6](theorems.tsv#L727-L732) |
| Lemma 8.7 | 81 | [A locally determined partition](erdos_szemeredi_sum_product_conjecture.tex#L6463) | [`SumProductProof.Separator.Step.load_le`](../lean/CrossingProof/MergeSize.lean) | [9](theorems.tsv#L733-L741) |
| Lemma 8.8 | 82 | [Recognition of panels](erdos_szemeredi_sum_product_conjecture.tex#L6583) | [`SumProductProof.Map.Euler.Net.edge_rank`](../lean/CrossingProof/EdgeRank.lean) | [12](theorems.tsv#L742-L753) |
| Lemma 8.9 | 84 | [Substitution in a panel](erdos_szemeredi_sum_product_conjecture.tex#L6701) | [`SumProductProof.Map.order_boundary`](../lean/CrossingProof/RouteBoundary.lean) | [3](theorems.tsv#L754-L756) |
| Theorem 8.10 | 85 | [Simultaneous compression](erdos_szemeredi_sum_product_conjecture.tex#L6788) | [`SumProductProof.sharp_compression`](../lean/CrossingProof/IntegerCompression.lean) | [4](theorems.tsv#L757-L760) |
| Corollary 8.11 | 85 | [Binary encoding of the records](erdos_szemeredi_sum_product_conjecture.tex#L6818) | [`SumProductProof.panel_compression`](../lean/CrossingProof/PanelCompression.lean) | [7](theorems.tsv#L761-L767) |
| Lemma 8.12 | 86 | [Separation of states from the graph](erdos_szemeredi_sum_product_conjecture.tex#L6873) | [`SumProductProof.Kit.assembly`](../lean/CrossingProof/AssemblyProperties.lean) | [11](theorems.tsv#L768-L778) |
| Lemma 8.13 | 87 | [Volume of a replacement](erdos_szemeredi_sum_product_conjecture.tex#L6970) | [`SumProductProof.Window.factor`](../lean/CrossingProof/ContractWindows.lean) | [8](theorems.tsv#L779-L786) |
| Lemma 8.14 | 88 | [Recording the alternatives](erdos_szemeredi_sum_product_conjecture.tex#L7014) | [`SumProductProof.Grammar.Zipper.flat_pack`](../lean/CrossingProof/WholeCopies.lean) | [10](theorems.tsv#L787-L796) |
| Lemma 8.15 | 89 | [Error from truncating a product](erdos_szemeredi_sum_product_conjecture.tex#L7093) | [`SumProductProof.factor_bounds`](../lean/CrossingProof/LowFactor.lean) | [8](theorems.tsv#L797-L804) |
| Lemma 8.16 | 89 | [Volume and error after one round](erdos_szemeredi_sum_product_conjecture.tex#L7129) | [`SumProductProof.Grammar.Ready.count`](../lean/CrossingProof/StructuralCount.lean) | [7](theorems.tsv#L805-L811) |
| Lemma 8.17 | 91 | [A single circuit for all bounded descriptions](erdos_szemeredi_sum_product_conjecture.tex#L7261) | [`SumProductProof.universal_host`](../lean/CrossingProof/UniversalHost.lean) | [8](theorems.tsv#L812-L819) |
| Lemma 8.18 | 91 | [A unique history for each legal packet](erdos_szemeredi_sum_product_conjecture.tex#L7297) | [`SumProductProof.CircuitBook.trace`](../lean/CrossingProof/ReadRequests.lean) | [8](theorems.tsv#L820-L827) |
| Lemma 8.19 | 92 | [Counting plans](erdos_szemeredi_sum_product_conjecture.tex#L7360) | [`SumProductProof.Slots.exists_sorted`](../lean/CrossingProof/SortedSlots.lean) | [8](theorems.tsv#L828-L835) |
| Lemma 8.20 | 92 | [Distributed verification](erdos_szemeredi_sum_product_conjecture.tex#L7402) | [`SumProductProof.Bitonic.merge_circle`](../lean/CrossingProof/ThresholdSort.lean) | [13](theorems.tsv#L836-L848) |
| Lemma 8.21 | 94 | [Realization of a circuit](erdos_szemeredi_sum_product_conjecture.tex#L7524) | [`SumProductProof.First.display`](../lean/CrossingProof/SignalDisplay.lean) | [6](theorems.tsv#L849-L854) |
| Lemma 8.22 | 95 | [A multiset description with sparse group totals](erdos_szemeredi_sum_product_conjecture.tex#L7587) | [`SumProductProof.first_compression`](../lean/CrossingProof/FirstCompression.lean) | [9](theorems.tsv#L855-L863) |
| Lemma 8.23 | 97 | [The panel for one group](erdos_szemeredi_sum_product_conjecture.tex#L7797) | [`SumProductProof.Second.Book.summary_of`](../lean/CrossingProof/GroupSummary.lean) | [9](theorems.tsv#L864-L872) |
| Lemma 8.24 | 98 | [Profile sum](erdos_szemeredi_sum_product_conjecture.tex#L7855) | [`SumProductProof.Second.Book.profile_identity`](../lean/CrossingProof/FamilySum.lean) | [6](theorems.tsv#L873-L878) |
| Lemma 8.25 | 98 | [A description within the size bound of the circuit](erdos_szemeredi_sum_product_conjecture.tex#L7896) | [`SumProductProof.second_compression`](../lean/CrossingProof/SecondCompression.lean) | [10](theorems.tsv#L879-L888) |

<details>
<summary>All declarations for Section 8</summary>

**8.1** `nc:main`

- [`SumProductProof.no_crossing`](../lean/CrossingProof/NoCrossing.lean)

**8.2** `nc:replace`

- [`SumProductProof.Patch.initial`](../lean/CrossingProof/PlaceGraph.lean)
- [`SumProductProof.Patch.Polygon.straighten`](../lean/CrossingProof/Straight.lean)
- [`SumProductProof.Patch.Polygon.Approx.exact_table`](../lean/CrossingProof/ExactTable.lean)
- [`SumProductProof.Patch.check_ports`](../lean/CrossingProof/PortFilter.lean)
- [`SumProductProof.patch_of_crossing`](../lean/CrossingProof/BoundedGraph.lean)

**8.3** `nc:span`

- [`SumProductProof.Patch.max_rows`](../lean/CrossingProof/ShortSpans.lean)
- [`SumProductProof.Patch.signed_basis`](../lean/CrossingProof/BasisRows.lean)
- [`SumProductProof.Patch.signed_family`](../lean/CrossingProof/SliceValues.lean)
- [`SumProductProof.Patch.spanning`](../lean/CrossingProof/SliceValues.lean)
- [`SumProductProof.Patch.Network.Joint.eval_graft`](../lean/CrossingProof/GraftTable.lean)
- [`SumProductProof.Patch.Decoder.leaf`](../lean/CrossingProof/ReadCut.lean)
- [`SumProductProof.Patch.Decoder.fork`](../lean/CrossingProof/ReadChildren.lean)
- [`SumProductProof.Patch.Decoder.finish`](../lean/CrossingProof/ReadRoot.lean)
- [`SumProductProof.Patch.Thin.fork`](../lean/CrossingProof/DecodeSlices.lean)
- [`SumProductProof.Patch.Thin.expand`](../lean/CrossingProof/DecodeSlices.lean)

**8.4** `nc:narrow`

- [`SumProductProof.Patch.Web.rect`](../lean/CrossingProof/CutIndex.lean)
- [`SumProductProof.Patch.thin_cut_bound`](../lean/CrossingProof/CutIndex.lean)
- [`SumProductProof.Patch.Polygon.Small.cut`](../lean/CrossingProof/ChordTable.lean)
- [`SumProductProof.Patch.Polygon.Small.interval_span`](../lean/CrossingProof/NarrowCuts.lean)
- [`SumProductProof.Patch.Allowed.split`](../lean/CrossingProof/Triangulation.lean)
- [`SumProductProof.Patch.triangulate`](../lean/CrossingProof/Triangulation.lean)
- [`SumProductProof.Patch.Polygon.Small.thin`](../lean/CrossingProof/NarrowCuts.lean)
- [`SumProductProof.Patch.Polygon.Approx.leaf`](../lean/CrossingProof/Branches.lean)

**8.5** `nc:straight`

- [`SumProductProof.Patch.energy_le`](../lean/CrossingProof/ChordTable.lean)
- [`SumProductProof.Patch.Quad.drop`](../lean/CrossingProof/Quadrilateral.lean)
- [`SumProductProof.Patch.Polygon.Spot.child`](../lean/CrossingProof/Uncross.lean)
- [`SumProductProof.Patch.Polygon.Approx.join`](../lean/CrossingProof/Branches.lean)
- [`SumProductProof.Patch.Polygon.Spot.replace`](../lean/CrossingProof/OneStep.lean)
- [`SumProductProof.Patch.Polygon.descent`](../lean/CrossingProof/Descent.lean)
- [`SumProductProof.Patch.Polygon.straighten`](../lean/CrossingProof/Straight.lean)

**8.6** `nc:arcs`

- [`SumProductProof.Map.order_boundary`](../lean/CrossingProof/RouteBoundary.lean)
- [`SumProductProof.Map.Minor.contraction`](../lean/CrossingProof/Contraction.lean)
- [`SumProductProof.Map.Euler.face_values`](../lean/CrossingProof/FaceGradient.lean)
- [`SumProductProof.Map.Euler.euler_bound`](../lean/CrossingProof/SurfaceCount.lean)
- [`SumProductProof.Map.Limited.arcs_le`](../lean/CrossingProof/EulerMinor.lean)
- [`SumProductProof.Map.Limited.sparse`](../lean/CrossingProof/EulerMinor.lean)

**8.7** `nc:sep`

- [`SumProductProof.Separator.Step.load_le`](../lean/CrossingProof/MergeSize.lean)
- [`SumProductProof.Separator.Step.progress`](../lean/CrossingProof/RoundGain.lean)
- [`SumProductProof.Separator.iterates`](../lean/CrossingProof/Iteration.lean)
- [`SumProductProof.Separator.growth`](../lean/CrossingProof/RoundCount.lean)
- [`SumProductProof.Separator.heavy_quantile`](../lean/CrossingProof/Coverage.lean)
- [`SumProductProof.Separator.Round.solved`](../lean/CrossingProof/OneRound.lean)
- [`SumProductProof.Separator.Round.step`](../lean/CrossingProof/OneRound.lean)
- [`SumProductProof.Separator.certificate`](../lean/CrossingProof/AllRounds.lean)
- [`SumProductProof.Separator.Fast.polynomial_partition`](../lean/CrossingProof/PartitionCost.lean)

**8.8** `nc:paneltest`

- [`SumProductProof.Map.Euler.Net.edge_rank`](../lean/CrossingProof/EdgeRank.lean)
- [`SumProductProof.Map.Euler.Net.criterion`](../lean/CrossingProof/EulerEquality.lean)
- [`SumProductProof.Map.Euler.Net.face_rank`](../lean/CrossingProof/FaceRank.lean)
- [`SumProductProof.Map.Euler.Net.criterion_local`](../lean/CrossingProof/FaceRank.lean)
- [`SumProductProof.Map.Euler.Runs.unique`](../lean/CrossingProof/FaceLabels.lean)
- [`SumProductProof.Map.Euler.Runs.Ordered.count`](../lean/CrossingProof/TerminalCount.lean)
- [`SumProductProof.PanelChecker.panel_iff`](../lean/CrossingProof/PanelCriteria.lean)
- [`SumProductProof.PanelChecker.card`](../lean/CrossingProof/PanelAlphabet.lean)
- [`SumProductProof.PanelChecker.fill_sound`](../lean/CrossingProof/PanelVerification.lean)
- [`SumProductProof.PanelChecker.fill_unique`](../lean/CrossingProof/PanelVerification.lean)
- [`SumProductProof.PanelCert.rooted`](../lean/CrossingProof/PanelCert.lean)
- [`SumProductProof.Map.Panel.sparse`](../lean/CrossingProof/Panel.lean)

**8.9** `nc:sub`

- [`SumProductProof.Map.order_boundary`](../lean/CrossingProof/RouteBoundary.lean)
- [`SumProductProof.Window.glue_preconn_iff`](../lean/CrossingProof/WindowGlue.lean)
- [`SumProductProof.Window.glue_subs`](../lean/CrossingProof/Substitute.lean)

**8.10** `nc:integer`

- [`SumProductProof.sharp_compression`](../lean/CrossingProof/IntegerCompression.lean)
- [`SumProductProof.patch_compression`](../lean/CrossingProof/IntegerCompression.lean)
- [`SumProductProof.Grammar.Params.Plan.iterate`](../lean/CrossingProof/InductPanel.lean)
- [`SumProductProof.Grammar.Params.Plan.finish`](../lean/CrossingProof/FinishPanel.lean)

**8.11** `nc:compression`

- [`SumProductProof.panel_compression`](../lean/CrossingProof/PanelCompression.lean)
- [`SumProductProof.Grammar.real_parameters`](../lean/CrossingProof/FamilyEstimate.lean)
- [`SumProductProof.Grammar.encode_sharp`](../lean/CrossingProof/AcceptedCodes.lean)
- [`SumProductProof.Grammar.Encoded.allowed_iff`](../lean/CrossingProof/AcceptedCodes.lean)
- [`SumProductProof.Grammar.block_room`](../lean/CrossingProof/RecordWidth.lean)
- [`SumProductProof.Scale.power_input`](../lean/CrossingProof/RealWidth.lean)
- [`SumProductProof.Scale.power_output`](../lean/CrossingProof/RealWidth.lean)

**8.12** `nc:reset`

- [`SumProductProof.Kit.assembly`](../lean/CrossingProof/AssemblyProperties.lean)
- [`SumProductProof.Kit.must_root`](../lean/CrossingProof/AssemblyProperties.lean)
- [`SumProductProof.Grammar.Init.uniform`](../lean/CrossingProof/FixedPanel.lean)
- [`SumProductProof.Grammar.Init.states_of_rows`](../lean/CrossingProof/InitialStates.lean)
- [`SumProductProof.Grammar.Init.bundle`](../lean/CrossingProof/InitialProduct.lean)
- [`SumProductProof.Grammar.Init.budgeted`](../lean/CrossingProof/InitialProduct.lean)
- [`SumProductProof.Kit.Refines.bijective`](../lean/CrossingProof/ExactRefinement.lean)
- [`SumProductProof.Kit.Refines.value`](../lean/CrossingProof/ExactRefinement.lean)
- [`SumProductProof.Grammar.reset`](../lean/CrossingProof/Refresh.lean)
- [`SumProductProof.Deck.bundle_eq`](../lean/CrossingProof/BundleFiber.lean)
- [`SumProductProof.Grammar.Budgeted.on_deck`](../lean/CrossingProof/BundleFiber.lean)

**8.13** `nc:choices`

- [`SumProductProof.Window.factor`](../lean/CrossingProof/ContractWindows.lean)
- [`SumProductProof.Window.deck_factor`](../lean/CrossingProof/ContractWindows.lean)
- [`SumProductProof.Grammar.Params.cooled_bounds`](../lean/CrossingProof/RetainPart.lean)
- [`SumProductProof.Grammar.Params.fresh_bounds`](../lean/CrossingProof/RenewPart.lean)
- [`SumProductProof.Grammar.Params.alternatives`](../lean/CrossingProof/ChoosePatches.lean)
- [`SumProductProof.Grammar.Params.Correct.factor_old`](../lean/CrossingProof/TableSize.lean)
- [`SumProductProof.Grammar.Params.Correct.factor_alt`](../lean/CrossingProof/TableSize.lean)
- [`SumProductProof.Grammar.Params.Correct.factor_count`](../lean/CrossingProof/TableSize.lean)

**8.14** `nc:store`

- [`SumProductProof.Grammar.Zipper.flat_pack`](../lean/CrossingProof/WholeCopies.lean)
- [`SumProductProof.Grammar.Zipper.pack_flat`](../lean/CrossingProof/WholeCopies.lean)
- [`SumProductProof.Grammar.CutDeck.unique`](../lean/CrossingProof/UniqueParts.lean)
- [`SumProductProof.Grammar.CutDeck.exhibit`](../lean/CrossingProof/FixedWiring.lean)
- [`SumProductProof.Grammar.CutDeck.Catalog.sound`](../lean/CrossingProof/NewAssembly.lean)
- [`SumProductProof.Grammar.CutDeck.Catalog.injective`](../lean/CrossingProof/ChoiceBijection.lean)
- [`SumProductProof.Grammar.CutDeck.Catalog.surj`](../lean/CrossingProof/ChoiceBijection.lean)
- [`SumProductProof.Grammar.CutDeck.Catalog.weight`](../lean/CrossingProof/ChoiceTotals.lean)
- [`SumProductProof.Grammar.Params.Correct.charge_bound`](../lean/CrossingProof/UpdatedCharge.lean)
- [`SumProductProof.Grammar.Params.Correct.well`](../lean/CrossingProof/UpdatedWell.lean)

**8.15** `nc:clipprod`

- [`SumProductProof.factor_bounds`](../lean/CrossingProof/LowFactor.lean)
- [`SumProductProof.low_set_cost`](../lean/CrossingProof/DeepTerms.lean)
- [`SumProductProof.too_deep`](../lean/CrossingProof/DeepTerms.lean)
- [`SumProductProof.clip_prod`](../lean/CrossingProof/Clipping.lean)
- [`SumProductProof.Clip.high_bound`](../lean/CrossingProof/ClipRange.lean)
- [`SumProductProof.Clip.lower`](../lean/CrossingProof/ClipRange.lean)
- [`SumProductProof.Grammar.Params.accept_sum`](../lean/CrossingProof/Tariffs.lean)
- [`SumProductProof.Grammar.Params.exponent_sum`](../lean/CrossingProof/Tariffs.lean)

**8.16** `nc:pround`

- [`SumProductProof.Grammar.Ready.count`](../lean/CrossingProof/StructuralCount.lean)
- [`SumProductProof.Grammar.Params.joint_value`](../lean/CrossingProof/JointWeight.lean)
- [`SumProductProof.Grammar.Params.joint_shrink`](../lean/CrossingProof/JointVolume.lean)
- [`SumProductProof.Grammar.Step.fiber`](../lean/CrossingProof/TupleEstimate.lean)
- [`SumProductProof.Grammar.Step.budgeted`](../lean/CrossingProof/TupleLimit.lean)
- [`SumProductProof.Grammar.Step.bounds`](../lean/CrossingProof/TupleLimit.lean)
- [`SumProductProof.Grammar.Step.near`](../lean/CrossingProof/PanelRound.lean)

**8.17** `nc:host`

- [`SumProductProof.universal_host`](../lean/CrossingProof/UniversalHost.lean)
- [`SumProductProof.Host.diagonal`](../lean/CrossingProof/UniversalHost.lean)
- [`SumProductProof.Host.verifier_count`](../lean/CrossingProof/UniversalHost.lean)
- [`SumProductProof.Host.val_eq_one_add`](../lean/CrossingProof/PinEvaluation.lean)
- [`SumProductProof.Soup.val_by_pin`](../lean/CrossingProof/PinEvaluation.lean)
- [`SumProductProof.Scale.host_powers`](../lean/CrossingProof/NumericalHost.lean)
- [`SumProductProof.Host.Fast.joint`](../lean/CrossingProof/NumericalHost.lean)
- [`SumProductProof.Host.Fast.three`](../lean/CrossingProof/NumericalHost.lean)

**8.18** `nc:memory`

- [`SumProductProof.CircuitBook.trace`](../lean/CrossingProof/ReadRequests.lean)
- [`SumProductProof.CircuitBook.table_iff`](../lean/CrossingProof/ReadRequests.lean)
- [`SumProductProof.Host.width_bound`](../lean/CrossingProof/QueryBudget.lean)
- [`SumProductProof.Host.control_size`](../lean/CrossingProof/QueryBudget.lean)
- [`SumProductProof.Host.Sim.test_legal`](../lean/CrossingProof/SeatLicense.lean)
- [`SumProductProof.Host.Sim.exists_session`](../lean/CrossingProof/SeatLicense.lean)
- [`SumProductProof.Host.Sim.Session.accepted`](../lean/CrossingProof/SeatLicense.lean)
- [`SumProductProof.Host.fast_packet`](../lean/CrossingProof/SeatBounds.lean)

**8.19** `nc:plans`

- [`SumProductProof.Slots.exists_sorted`](../lean/CrossingProof/SortedSlots.lean)
- [`SumProductProof.Slots.unique`](../lean/CrossingProof/SortedSlots.lean)
- [`SumProductProof.Host.Sim.Session.admissible_plans`](../lean/CrossingProof/PinnedRows.lean)
- [`SumProductProof.Host.Sim.Session.score_pinCounts`](../lean/CrossingProof/PinnedRows.lean)
- [`SumProductProof.Host.balance_pid`](../lean/CrossingProof/AddressTotals.lean)
- [`SumProductProof.Host.hits_bound`](../lean/CrossingProof/AddressTotals.lean)
- [`SumProductProof.Host.permitted_iff`](../lean/CrossingProof/PostingTest.lean)
- [`SumProductProof.Host.admissible_iff`](../lean/CrossingProof/PostingTest.lean)

**8.20** `nc:network`

- [`SumProductProof.Bitonic.merge_circle`](../lean/CrossingProof/ThresholdSort.lean)
- [`SumProductProof.Bitonic.monotone`](../lean/CrossingProof/ThresholdSort.lean)
- [`SumProductProof.Bitonic.fixed`](../lean/CrossingProof/ThresholdSort.lean)
- [`SumProductProof.Bitonic.layers_sort`](../lean/CrossingProof/LayerSort.lean)
- [`SumProductProof.Host.sorter_depth`](../lean/CrossingProof/NetSort.lean)
- [`SumProductProof.Host.sorted_iff`](../lean/CrossingProof/NetSort.lean)
- [`SumProductProof.Host.shift_output`](../lean/CrossingProof/RippleNetwork.lean)
- [`SumProductProof.Host.Cargo.check_iff`](../lean/CrossingProof/RunCertificate.lean)
- [`SumProductProof.Host.Cargo.fast_cert`](../lean/CrossingProof/RunBudget.lean)
- [`SumProductProof.Host.passed_iff`](../lean/CrossingProof/LocalState.lean)
- [`SumProductProof.Host.fast_state`](../lean/CrossingProof/StateSize.lean)
- [`SumProductProof.Host.length_ok`](../lean/CrossingProof/StateSize.lean)
- [`SumProductProof.Host.test_pass`](../lean/CrossingProof/StateSize.lean)

**8.21** `nc:array`

- [`SumProductProof.First.display`](../lean/CrossingProof/SignalDisplay.lean)
- [`SumProductProof.First.Display.recover`](../lean/CrossingProof/MatrixInverse.lean)
- [`SumProductProof.First.row_formula`](../lean/CrossingProof/RowFlux.lean)
- [`SumProductProof.First.disk_array`](../lean/CrossingProof/DiskArray.lean)
- [`SumProductProof.First.Display.eval`](../lean/CrossingProof/TileEvaluation.lean)
- [`SumProductProof.First.circuit_panel`](../lean/CrossingProof/CircuitPanel.lean)

**8.22** `nc:phaseA`

- [`SumProductProof.first_compression`](../lean/CrossingProof/FirstCompression.lean)
- [`SumProductProof.first_formatted`](../lean/CrossingProof/SecondCompression.lean)
- [`SumProductProof.First.panel_of_host`](../lean/CrossingProof/HostPanel.lean)
- [`SumProductProof.Scale.evaluate_settings`](../lean/CrossingProof/Synchronized.lean)
- [`SumProductProof.First.joint_error`](../lean/CrossingProof/JointError.lean)
- [`SumProductProof.First.Annotation.exact_sum`](../lean/CrossingProof/SignedIdentity.lean)
- [`SumProductProof.First.small_rows`](../lean/CrossingProof/SparseGuarantee.lean)
- [`SumProductProof.Soup.Brief.budget`](../lean/CrossingProof/TotalCircuit.lean)
- [`SumProductProof.Soup.Brief.bounded`](../lean/CrossingProof/PaddedCircuit.lean)

**8.23** `nc:gpanel`

- [`SumProductProof.Second.Book.summary_of`](../lean/CrossingProof/GroupSummary.lean)
- [`SumProductProof.Second.Book.reports_unique`](../lean/CrossingProof/GroupSummary.lean)
- [`SumProductProof.Second.Book.word_inj`](../lean/CrossingProof/SummaryCode.lean)
- [`SumProductProof.Second.Book.term_pos`](../lean/CrossingProof/SummaryCode.lean)
- [`SumProductProof.Second.Book.term_le`](../lean/CrossingProof/SummaryCode.lean)
- [`SumProductProof.Second.Book.pass_test`](../lean/CrossingProof/VerifyGuesses.lean)
- [`SumProductProof.Second.Book.witness_fast`](../lean/CrossingProof/VerifyGuesses.lean)
- [`SumProductProof.Second.Book.build_panel`](../lean/CrossingProof/GroupPanels.lean)
- [`SumProductProof.Second.Book.panels`](../lean/CrossingProof/GroupPanels.lean)

**8.24** `nc:profile`

- [`SumProductProof.Second.Book.profile_identity`](../lean/CrossingProof/FamilySum.lean)
- [`SumProductProof.Second.Book.profile_count`](../lean/CrossingProof/ProfileCount.lean)
- [`SumProductProof.Second.Book.ports`](../lean/CrossingProof/LibraryBudget.lean)
- [`SumProductProof.Second.Book.error_room`](../lean/CrossingProof/LibraryBudget.lean)
- [`SumProductProof.Second.stages`](../lean/CrossingProof/SecondStage.lean)
- [`SumProductProof.Second.Stage.approximate`](../lean/CrossingProof/SecondStage.lean)

**8.25** `nc:phaseB`

- [`SumProductProof.second_compression`](../lean/CrossingProof/SecondCompression.lean)
- [`SumProductProof.Second.Book.chain_unique`](../lean/CrossingProof/UniqueChain.lean)
- [`SumProductProof.Second.Book.recover_pages`](../lean/CrossingProof/PageRecovery.lean)
- [`SumProductProof.Second.Stage.restore`](../lean/CrossingProof/ExactTiles.lean)
- [`SumProductProof.Second.Stage.inside_iff`](../lean/CrossingProof/PageTests.lean)
- [`SumProductProof.Second.Stage.valid_iff`](../lean/CrossingProof/FullAcceptance.lean)
- [`SumProductProof.Second.Stage.packet_inj`](../lean/CrossingProof/FullAcceptance.lean)
- [`SumProductProof.Second.Stage.identity`](../lean/CrossingProof/CompressedIdentity.lean)
- [`SumProductProof.Second.Stage.near`](../lean/CrossingProof/CompressedIdentity.lean)
- [`SumProductProof.Second.Stage.bounded`](../lean/CrossingProof/HostLimits.lean)

**Support** `ch:nc`

- [`SumProductProof.CrossingRule`](../lean/CrossingStatement.lean)
- [`SumProductProof.Near`](../lean/CrossingProof/ModuloTwo.lean)
- [`SumProductProof.Map.partition`](../lean/CrossingProof/LocalTables.lean)
- [`SumProductProof.Patch.clip`](../lean/CrossingProof/Window.lean)
- [`SumProductProof.Patch.terminal_digits`](../lean/CrossingProof/TailDigits.lean)
- [`SumProductProof.Patch.Piece.Bounds.filtered`](../lean/CrossingProof/PortFilter.lean)
- [`SumProductProof.Map.Disk`](../lean/CrossingProof/Boundary.lean)
- [`SumProductProof.Map.Limited`](../lean/CrossingProof/ClosedWords.lean)
- [`SumProductProof.Separator.Fast.polynomial_partition`](../lean/CrossingProof/PartitionCost.lean)
- [`SumProductProof.PanelChecker.panel_certificate`](../lean/CrossingProof/LocalPanel.lean)
- [`SumProductProof.Grammar.Params.plan`](../lean/CrossingProof/PlanExists.lean)
- [`SumProductProof.Soup.BoundedData`](../lean/CrossingProof/BoundedRows.lean)
- [`SumProductProof.Host.fast_state`](../lean/CrossingProof/StateSize.lean)
- [`SumProductProof.Host.test_pass`](../lean/CrossingProof/StateSize.lean)
- [`SumProductProof.Host.verifier_fast`](../lean/CrossingProof/ProcessorTable.lean)
- [`SumProductProof.Host.wire_cases`](../lean/CrossingProof/CableGluing.lean)
- [`SumProductProof.Host.verifier_count`](../lean/CrossingProof/UniversalHost.lean)
- [`SumProductProof.First.panel_of_host`](../lean/CrossingProof/HostPanel.lean)
- [`SumProductProof.Scale.inject_words`](../lean/CrossingProof/Synchronized.lean)
- [`SumProductProof.First.Library.Trace.recovered`](../lean/CrossingProof/JobRecovery.lean)
- [`SumProductProof.First.Library.Pages.unique`](../lean/CrossingProof/PageEdges.lean)
- [`SumProductProof.First.Library.Pages.split_area`](../lean/CrossingProof/ParallelBandBound.lean)
- [`SumProductProof.First.Library.Pages.cancel`](../lean/CrossingProof/ParallelBandBound.lean)
- [`SumProductProof.First.Library.Pages.limited`](../lean/CrossingProof/ParallelBandBound.lean)
- [`SumProductProof.Separator.sharp_growth`](../lean/CrossingProof/SharpGrowth.lean)
- [`SumProductProof.First.Annotation.send_bijective`](../lean/CrossingProof/SignedIdentity.lean)
- [`SumProductProof.First.Annotation.exact_sum`](../lean/CrossingProof/SignedIdentity.lean)
- [`SumProductProof.First.crossing_count`](../lean/CrossingProof/Savings.lean)
- [`SumProductProof.First.leftovers`](../lean/CrossingProof/Savings.lean)
- [`SumProductProof.Separator.Fast.top_cost`](../lean/CrossingProof/LinearBudget.lean)
- [`SumProductProof.Separator.Fast.stampLen`](../lean/CrossingProof/SharpChecker.lean)
- [`SumProductProof.First.Library.row_len`](../lean/CrossingProof/FullRow.lean)
- [`SumProductProof.First.Library.row_fast`](../lean/CrossingProof/FullRow.lean)
- [`SumProductProof.Second.Book`](../lean/CrossingProof/SecondBook.lean)
- [`SumProductProof.Second.Stage.cell_bits`](../lean/CrossingProof/TableSizes.lean)
- [`SumProductProof.Second.Stage.dye_bits`](../lean/CrossingProof/TableSizes.lean)
- [`SumProductProof.Second.Stage.row_fast`](../lean/CrossingProof/RowDecoder.lean)
- [`SumProductProof.Second.Stage.coord_len`](../lean/CrossingProof/RowDecoder.lean)
- [`SumProductProof.Second.Stage.all_run`](../lean/CrossingProof/CombinedChannels.lean)
- [`SumProductProof.Second.Stage.all_ext`](../lean/CrossingProof/CombinedChannels.lean)
- [`SumProductProof.Second.Stage.threshold_bit`](../lean/CrossingProof/CombinedChannels.lean)
- [`SumProductProof.Second.Stage.padded`](../lean/CrossingProof/HostLimits.lean)
- [`SumProductProof.no_crossing`](../lean/CrossingProof/NoCrossing.lean)
- [`SumProductProof.Scale.by_nat`](../lean/CrossingProof/PanelScales.lean)
- [`SumProductProof.universal_host`](../lean/CrossingProof/UniversalHost.lean)
- [`SumProductProof.first_formatted`](../lean/CrossingProof/SecondCompression.lean)
- [`SumProductProof.second_compression`](../lean/CrossingProof/SecondCompression.lean)

</details>

## Appendix A

**From the crossing obstruction to the four estimates**

This appendix belongs to the index. The ten links below follow the construction in the direction in which the formal proofs are assembled.

**Support** `sec:formal`

- [`SumProductProof.no_crossing`](../lean/CrossingProof/NoCrossing.lean) — The crossing rule fails.
- [`Ledger.nonTree_independent`](../lean/NoCrossingBridge.lean) — Four sites distinguish the crossing from both other pairings.
- [`Ledger.real_test_independent`](../lean/RealTestProof.lean) — A minimal price satisfies the real approximation estimate.
- [`Ledger.Least.calibrated`](../lean/GeometricReduction.lean) — The price satisfies all seven conditions for the arithmetic comparison.
- [`Ledger.NonTree.source`](../lean/GeometricReduction.lean) — The geometric obstruction gives a price with the required properties.
- [`source_independent`](../lean/IndependentSource.lean) — Such a price exists without an extra hypothesis.
- [`DirectResults.sparse`](../lean/BoardDirectResults.lean) — Integer rows obey the sparsity estimate.
- [`DirectResults.short_lists`](../lean/BoardDirectResults.lean) — Short residue lists admit only a bounded number of solutions.
- [`DirectResults.bounds`](../lean/BoardDirectResults.lean) — The arithmetic estimate implies all four growth bounds.
- [`IndependentResults.bounds`](../lean/IndependentResults.lean) — The four conclusions follow for the price constructed above.
