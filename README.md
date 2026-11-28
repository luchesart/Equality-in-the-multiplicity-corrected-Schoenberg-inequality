# The multiplicity-corrected Schoenberg inequality in Lean 4

Latchezar P. Tomov

## Read the proof and try it in Lean

Download [the interactive proof map](index.html) and open it in a browser. Select a theorem, follow its proof step by step, and change the parameters in its numerical example. Each step links to the corresponding Lean declaration. The map works offline.

The [single-file proof](Schoenberg_Equality_Live.lean) contains the full argument and its worked examples. To explore it in the browser on GitHub, choose **Code → Codespaces → Create codespace**. The first setup fetches the pinned Lean toolchain and mathlib cache and builds the modular project. In the editor, place the cursor inside a proof to inspect its goals in the Lean Infoview.

| Result in the paper | Search for this declaration in the single file |
| --- | --- |
| Theorem 1.1, classification of equality | `SchoenbergStarter.polynomial_equality_iff` |
| Theorem 1.1, lower bound for the gap | `SchoenbergStarter.polynomial_radial_gap` |
| Proposition 5.1, the sharp boundary count | `SchoenbergStarter.Crossing.sharp_boundary_count` |
| Proposition 5.2, the prescribed critical multiplicity | `SchoenbergStarter.Boundary.prescribed_boundary_factor` |

After setup, run `lake env lean Schoenberg_Equality_Live.lean` in the project root to check the single file from start to finish. The commands at the end print the axiom dependencies for the main theorems and worked examples. To check the modular version, run `lake build`.

The public Lean Web editor can also load this file. After publishing the repository, copy the file's **Raw** URL and append it to `https://live.lean-lang.org/#url=`. The web editor uses its server's mathlib environment. The Codespaces configuration uses the exact versions in this repository. [Lean Web URL options](https://github.com/leanprover-community/lean4web/blob/main/doc/Usage.md#url-arguments)

To publish the map from this repository, keep `index.html` at the root. In **Settings → Pages**, choose **Deploy from a branch**, select the branch containing the file and choose **/(root)**.

## From the root hull to zero dynamics

The [published proof map](https://luchesart.github.io/Equality-in-the-multiplicity-corrected-Schoenberg-inequality/) includes interactive numerical examples. For the map packaged with this release, open `index.html` in the GitHub bundle.

The isoperimetric characterization uses the perimeter of a counterclockwise boundary of the root hull and its shoelace area. Polygonal equality forces its sides to turn through equal angles. The strict change in the polygon constant as the vertex count increases accounts for roots that lie inside the hull or on its edges. Relative multiplicities supply the remaining condition for corrected Schoenberg equality.

Give each distinct root of a degree-`n` polynomial `p` a residue equal to its multiplicity divided by `n`. The corresponding diagonal system has transfer function `p′/(n p)`. A unique input keeps the output zero, and the constrained state evolves on the orthogonal complement of the source vector. A centered regular polygon with equal residues has exact nilpotency index `K − 1` there. For a stable equilateral triangle of radius one half, doubling one polynomial-root multiplicity keeps the three poles and splits the double transmission zero into two simple zeros. In positive feedback the sharp boundary count bounds the number of unit-circle locations reached as the gain varies.

| Application | Source |
| --- | --- |
| Sharp perimeter–area inequality and equality criterion | [PolygonSharp](SchoenbergStarter/PolygonSharp.lean) |
| Isoperimetric characterization of the polynomial equality | [IsoperimetricHull](SchoenbergStarter/IsoperimetricHull.lean) |
| Transfer function and the unique output-nulling input | [ControlRealization](SchoenbergStarter/ControlRealization.lean), [ControlPolynomial](SchoenbergStarter/ControlPolynomial.lean) |
| Deadbeat zero dynamics on the centered polygon | [ControlDeadbeat](SchoenbergStarter/ControlDeadbeat.lean) |
| Stable triangle, changed residues and the split zeros | [ControlTriangle](SchoenbergStarter/ControlTriangle.lean), [DeadbeatTriangle](audit/DeadbeatTriangle.lean) |
| The same equilateral hull with equal and unequal multiplicities | [IsoperimetricTriangle](audit/IsoperimetricTriangle.lean) |
| Sharp positive-feedback pole count and two exact gains | [ControlFeedback](SchoenbergStarter/ControlFeedback.lean) |

After `lake build`, run `bash audit/check-all-axioms.sh` to reproduce the [project-wide axiom audit](audit/all-theorems.txt). It checks all 985 compiled theorem declarations, including private and compiler-generated declarations.

## The equality theorem

For every complex polynomial `p` of degree at least two, **`SchoenbergStarter.polynomial_equality_iff`** proves that `polynomialDeficit p = polynomialCorrection p` holds exactly when the distinct roots lie on an affine real line in the complex plane, or

$$
p(z)=A((z-w)^K-B)^m,\qquad K\ge 3,\quad m\ge 1,\quad AB\ne 0.
$$

In the second case the roots are the vertices of a regular polygon and each has multiplicity `m`. On a line their multiplicities are arbitrary. The endpoint is in [PolynomialClassification.lean](SchoenbergStarter/PolynomialClassification.lean). The underlying inequality for the same input is `SchoenbergStarter.polynomial_corrected_schoenberg`.

The code computes the centroid and variance from the actual multiset of roots of `p`. The deficit counts every root of the derivative with multiplicity. To compute the correction, take each distinct derivative root `w` at which `p` is nonzero. If its derivative multiplicity is `r`, sum the `r − 1` smallest squared distances to distinct roots of `p`. The minimum runs over sets of that cardinality, so tied distances give the same value.

| Step | Lean source |
| --- | --- |
| Enumerate the distinct roots and recover the original polynomial with its leading coefficient. | [ActualPolynomial](SchoenbergStarter/ActualPolynomial.lean) |
| Construct the orthonormal source complement and a triangular representation of its compression. | [Basis](SchoenbergStarter/Basis.lean), [Flag](SchoenbergStarter/Flag.lean), [SourceSchur](SchoenbergStarter/SourceSchur.lean) |
| Compute the centred Frobenius energy and the energy of each column after removing its diagonal entry. | [Frobenius](SchoenbergStarter/Frobenius.lean), [CoordinateEnergy](SchoenbergStarter/CoordinateEnergy.lean) |
| Bound a group of columns by the sum of its nearest squared distances and sum over actual multiplicities. | [Column](SchoenbergStarter/Column.lean), [Nearest](SchoenbergStarter/Nearest.lean), [Correction](SchoenbergStarter/Correction.lean) |
| Deduce the inequality for positive normalized masses, then for the roots of the polynomial and its derivative. | [Grouped](SchoenbergStarter/Grouped.lean), [PolynomialDeficit](SchoenbergStarter/PolynomialDeficit.lean), [StepOne](SchoenbergStarter/StepOne.lean) |
| Check that the genuine critical multiset of `X^3 − 1` consists of two zeros and its distance correction equals one. | [CubicCheck](SchoenbergStarter/CubicCheck.lean) |

## Step 2. The residual at a multiple critical point

The theorem `SchoenbergStarter.polynomial_radial_gap` takes a complex polynomial of degree at least two and a point `w` with `p.eval w ≠ 0` and `2 ≤ p.derivative.rootMultiplicity w`. Write \(d_-\) and \(d_+\) for its nearest and farthest distances to the distinct roots and \(t_{\min}\) for the least root multiplicity divided by the degree. Lean proves

$$
\Delta-E \;\ge\; t_{\min} (d_-/d_+)^4 (d_+^2-d_-^2).
$$

The second vector in the Jordan chain has coordinates proportional to the square-root source weights divided by the squared root displacements. Its squared coordinate sizes control how much weight can be transferred from a farthest root to a nearest root. This gives a positive residual whenever those two radii differ. At corrected equality all roots therefore lie on a circle centred at `w`.

| Part of the argument | Source |
| --- | --- |
| A Schur basis adapted to a two-vector chain and the explicit chain at a repeated numerator zero | [ChainSchur](SchoenbergStarter/ChainSchur.lean), [RadialChain](SchoenbergStarter/RadialChain.lean), [SourceChainSchur](SchoenbergStarter/SourceChainSchur.lean) |
| Bound the contribution of the chosen block and keep the other blocks' full corrections | [RadialColumn](SchoenbergStarter/RadialColumn.lean), [RadialCoordinates](SchoenbergStarter/RadialCoordinates.lean), [RadialNearest](SchoenbergStarter/RadialNearest.lean), [RadialFiber](SchoenbergStarter/RadialFiber.lean), [SchurAccounting](SchoenbergStarter/SchurAccounting.lean) |
| Assemble the weighted inequality and specialize it to the original polynomial | [RadialGrouped](SchoenbergStarter/RadialGrouped.lean), [RadialPolynomial](SchoenbergStarter/RadialPolynomial.lean) |
| A genuine triple critical point with roots at two different distances | [RadialExample](audit/RadialExample.lean) |

## Steps 3 and 4. Why equality leaves just two possibilities

At a simple genuine critical point, saturation of the column estimate forces all displacements from that point to have the same direction up to sign. The roots therefore lie on one real line. If every genuine critical point is multiple, the radial estimate puts all the distinct roots on a circle around each such point. The first reciprocal moment identifies its centre with the weighted barycentre. Thus there is just one genuine critical position. After translation and scaling, the vanishing circle moments make the columns of the square weighted Vandermonde matrix orthonormal, so its rows are orthonormal too. The squared norm of row `i` is `K * t i`, giving equal masses. The inner products of different rows force every ratio of two nodes to be a `K`-th root of unity.

| Part of the argument | Source |
| --- | --- |
| Isolate a simple position in a Schur basis and derive the common line | [SimpleSchur](SchoenbergStarter/SimpleSchur.lean), [SimpleEquality](SchoenbergStarter/SimpleEquality.lean), [LineGeometry](SchoenbergStarter/LineGeometry.lean) |
| Identify the centre and recover the weights and polygon from the circle moments | [MultiplePolygon](SchoenbergStarter/MultiplePolygon.lean), [CircleMoments](SchoenbergStarter/CircleMoments.lean), [GroupedNecessity](SchoenbergStarter/GroupedNecessity.lean) |
| Prove equality on a line and for translated, scaled regular polygons with equal weights | [CollinearConverse](SchoenbergStarter/CollinearConverse.lean), [PolygonConverse](SchoenbergStarter/PolygonConverse.lean), [RegularGroupedConverse](SchoenbergStarter/RegularGroupedConverse.lean) |
| Classify arbitrary normalized positive real weights and specialize to the roots of a polynomial | [GroupedEquality](SchoenbergStarter/GroupedEquality.lean), [PolynomialClassification](SchoenbergStarter/PolynomialClassification.lean) |
| Check both equality families on explicit polynomials: a shifted triangle with double roots and a cubic with two distinct real roots of unequal multiplicities | [EqualityExamples](audit/EqualityExamples.lean) |

## The worked examples in Section 4

For `(X−3)²((X+1)²+2)`, Lean computes the centroid 1 and variance 5 from the actual roots, the deficit 4 and correction 3, and the radial lower bound 1/6 for their difference. The two nearest roots tie and the residual is one. For the quintic `X^5−(10/3)X³+5X`, the derivative has two double zeros at `1` and `−1` and neither is a root of the polynomial. At corrected equality both would have to coincide with the root centroid, so the inequality is strict.

[Quartic calculations](audit/QuarticData.lean) · [Quartic correction and radial bound](audit/QuarticExample.lean) · [Quintic example](audit/QuinticCrossing.lean) · [Centroid corollary](SchoenbergStarter/CriticalCenter.lean)

## Proposition 5.1. The sharp boundary count

For a nonzero numerator `N` of degree at most `B − 2` and a denominator `P` of degree `B ≥ 2` with all its zeros in the open unit disk, let `S` consist of the points `b` with modulus one for which `b N(b)/P(b)` is real and nonnegative. [`sharp_boundary_count`](SchoenbergStarter/BoundaryCrossingCount.lean) proves that `S` is finite and has at most `2B − 3` elements. For every such `B` it also gives a real numerator with `N(0) ≠ 0` and denominator `X^B` for which `S` has exactly that cardinality and every counted value is strictly positive. Two different points can give the same value.

| Step | Lean source |
| --- | --- |
| Extend the reversed rational function across the disk and prove its boundary meets every ray from the origin away from zero | [BoundaryCrossingReverse](SchoenbergStarter/BoundaryCrossingReverse.lean), [BoundaryCrossingRay](SchoenbergStarter/BoundaryCrossingRay.lean) |
| Encode all real crossings by a nonzero polynomial of degree at most `2B − 2` and remove one strictly negative crossing | [BoundaryCrossingUpper](SchoenbergStarter/BoundaryCrossingUpper.lean) |
| Construct the real polynomials and establish positivity at the point from which the nodes separate | [BoundaryCrossingFamily](SchoenbergStarter/BoundaryCrossingFamily.lean), [BoundaryCrossingBase](SchoenbergStarter/BoundaryCrossingBase.lean) |
| Split the nodes on the unit circle, preserve positivity at every node, and reflect the numerator back to the original rational function | [BoundaryCrossingNodes](SchoenbergStarter/BoundaryCrossingNodes.lean), [BoundaryCrossingSharp](SchoenbergStarter/BoundaryCrossingSharp.lean), [BoundaryCrossingLift](SchoenbergStarter/BoundaryCrossingLift.lean) |
| Evaluate the three positive crossings and the negative crossing of the paper's cubic-denominator example | [CrossingExample](audit/CrossingExample.lean) |

## Proposition 5.2. A prescribed critical multiplicity at zero

For integers `m ≥ 2` and `k ≥ 3`, the boundary polynomial is represented by the polynomial geometric sum
$$
B_0(z)=(1+z+\cdots+z^{m-1})(1-z^m)^{k-1}.
$$
Multiplication by `1 − z` gives `(1 − z^m)^k`. The boundary roots have multiplicity `k` at each `m`-th root of unity except at 1, where the multiplicity is `k − 1`.

[`prescribed_boundary_factor`](SchoenbergStarter/BoundaryPrescribed.lean) proves that for every polynomial `A` of degree at most `m` with `A(0) = 1`, the derivative of `A B₀` has multiplicity at least `m` at zero exactly when `A = 1 − X + k X^m`. For this factor the multiplicity is exactly `m`. The theorem also counts the `m` distinct roots of `A`, all simple and of modulus strictly less than one.

| Part of the argument | Lean module |
| --- | --- |
| Construct the boundary polynomial and prove its prescribed multiplicities | [BoundaryDefinitions](SchoenbergStarter/BoundaryDefinitions.lean), [BoundarySupport](SchoenbergStarter/BoundarySupport.lean) |
| Compute the first nonconstant term of the product, `k X^(m+1)` | [BoundaryExpansion](SchoenbergStarter/BoundaryExpansion.lean) |
| Recover a normalized factor of bounded degree from its product's initial coefficients over a field of characteristic zero | [BoundaryUniqueness](SchoenbergStarter/BoundaryUniqueness.lean) |
| Show the trinomial has degree `m` and count its simple roots in the open unit disk | [BoundaryTrinomial](SchoenbergStarter/BoundaryTrinomial.lean) |
| Reproduce the example from the paper with `m=2` and `k=3`, including the derivative factorization | [BoundaryExample](audit/BoundaryExample.lean) |

## Build

The project uses Lean 4.24.0 and mathlib at commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. With the Lean toolchain manager installed, run the following in the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean SchoenbergStarter.lean
```

The default build checks both the main library and the worked examples imported by [audit.lean](audit.lean). The final command prints the axiom dependencies of the main declarations. [audit/axioms.txt](audit/axioms.txt) also records the checks for the examples.

## Results reused from the earlier projects

| Step in the written proof | Existing declaration |
| --- | --- |
| The derivative splits into the genuine numerator and the inherited root factors. | [`Source.derivative_sourcePolynomial`](PolynomialGeometry/Source.lean#L150) |
| A distinct source of nonzero weight is not a root of the grouped numerator. | [`Source.numerator_ne_zero_at_source`](PolynomialGeometry/Source.lean#L94) |
| The normalized numerator is monic of degree one less than the number of sources. | [`Source.numerator_isMonicOfDegree`](PolynomialGeometry/Source.lean#L207) |
| A zero of order at least r gives the first r vanishing reciprocal moments. | [`Source.moments_vanish_of_numerator_dvd`](PolynomialGeometry/Source.lean#L332) |
| Integer multiplicities give the polynomial and its cleared logarithmic derivative. | [`PolynomialRecovery.integer_source_polynomial`](PolynomialGeometry/PolynomialRecovery.lean#L69) |
| Off the sources this is the identity for the ordinary logarithmic derivative. | [`PolynomialRecovery.logarithmic_derivative_of_identity`](PolynomialGeometry/PolynomialRecovery.lean#L103) |
| The positive-weight grouped numerator is the characteristic polynomial of the compression. | [`CompressionDet.positive_weight_compression_charpoly`](PolynomialGeometry/CompressionDet.lean#L182) |
| The copy coordinates preserve the Hermitian inner product. | [`CopyEquivalence.copyCoordinateEquiv_unitary`](PolynomialGeometry/CopyEquivalence.lean#L82) |
| The operator splits into grouped compression and inherited scalar modes. | [`CopyEquivalence.copyCoordinateEquiv_block_action`](PolynomialGeometry/CopyEquivalence.lean#L94) |
| The inherited zero-sum space of a group with r+1 copies has dimension r. | [`Copies.inherited_dimension`](PolynomialGeometry/Copies.lean#L343) |
| The regular-polygon specialization uses K distinct unit nodes factoring X^K − 1. | [`WeightedRadius.center_nodes`](SchoenbergStarter/RegularPolygon.lean) |

In `Copies` and `CopyEquivalence`, `m i` is the number of copies beyond the first, so the corresponding source multiplicity in the paper is `m i + 1`. The determinant theorem takes positive masses and an orthonormal basis for the complement of the normalized square-root weight vector. The moment theorem takes divisibility by the prescribed power and separation from the source positions as hypotheses.

Lean verifies every numbered result in the paper: the classification and radial estimate of Theorem 1.1, the sharp boundary count of Proposition 5.1, and the prescribed multiplicity of Proposition 5.2.

## Provenance

The six files in `PolynomialGeometry/` are byte-for-byte extracts from L. P. Tomov, *Polynomial Geometry and Structured Discrete Dynamics*, Lean release v1.2.0. Their SHA-256 sums agree with the archived release audit. The original source archive is `Polynomial_Geometry_Lean4_v1.2.0.zip` (SHA-256 `7a283f01f9d44ff5b7c9e056d5d7e8ea22324c9eab3b97380b2c9ffdc51eae13`).

[Original project](https://github.com/luchesart/Polynomial-Geometry-and-Structured-Discrete-Dynamics)

The additional theorem `WeightedRadius.center_nodes` is copied verbatim from [Weighted_Radius_Live.lean](https://github.com/luchesart/Weighted-derivative-nearest-zero/blob/main/Weighted_Radius_Live.lean) in the weighted-derivative project. Only its surrounding imports and namespace wrapper have been selected for this starter.
