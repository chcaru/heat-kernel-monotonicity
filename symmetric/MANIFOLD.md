# Paper 03 verification ledger

The public [v1.0 edition](https://github.com/chcaru/heat-kernel-monotonicity/releases/tag/classification-v1.0) has a conditional general theorem. This ledger tracks development beyond that edition. Its [original reader](lean/ClassificationStatement.lean) still distinguishes the arbitrary-lattice theorem from the two conditional statements.

## What remains to prove

[PaperClaims.lean](lean/PolarHeat/PaperClaims.lean) defines four **targets**. The table below records which implications are proved. Each assertion about heat requires existence of a probability volume and a classical kernel and quantifies over every such pair. [PaperQuantifiers.lean](lean/PolarHeat/PaperQuantifiers.lean) spells out injectivity of the sequence of times, divergence of a sequence to infinity, strict comparison along all nonconstant minimizing segments and the single geodesic required for an eventual rise.

| Target | Status at the manifold level |
| --- | --- |
| 1.1 `GlobalClaim` | Open. [SymmetricInputs.classify](lean/PolarHeat/SymmetricInputs.lean) proves the four-way equivalence for the metric model under the [remaining hypotheses](HYPOTHESES.md). |
| 1.2 `IrreducibleClaim` | Open. A proof must construct restricted root coordinates and treat every allowed choice, including the fixed-geodesic conclusion for excluded forms. |
| 1.3 `TorusClaim` | [Torus.quotient](lean/PolarHeat/TorusTheorem.lean) proves existence and the full result for the Riemannian quotient with its lifted atlas. Transport to arbitrary isometric smooth realizations is open. [flat_metric](lean/PolarHeat/FlatGeodesic.lean) proves the full metric result for every full lattice, including an injective sequence, a complete geodesic and the zero-dimensional case. |
| 12.1 `FiniteClaim` | [GlobalClaim.finite](lean/PolarHeat/PaperClaims.lean) is proved. It still needs the general theorem. |

## Definitions and completed steps

* [Symmetric](lean/PolarHeat/SymmetricManifold.lean) uses mathlib's smooth Riemannian bundle, the equality of distance with the infimum of path lengths, compactness, connectedness and smooth involutive point isometries with differential minus the identity. Irreducibility of compact type requires a nontrivial compact simply connected Riemannian cover with no nontrivial metric product splitting.
* [Restricted](lean/PolarHeat/ManifoldList.lean) asks for the Riemannian exponential in an orthonormal identification of the full tangent space, its geodesics, the exact period lattice and the squared differential in the root directions. The test against the [Cartan table](lean/PolarHeat/IrreducibleTable.lean) is separate. The identification of this list with the model used by the conditional theorem remains open.
* For an arbitrary full lattice, [the atlas](lean/PolarHeat/TorusAtlas.lean) descends from the Euclidean covering. Its changes of coordinates are locally translations, its [tensor](lean/PolarHeat/TorusTensor.lean) is smooth and [reflections](lean/PolarHeat/TorusSymmetry.lean) give point symmetries. [Curve lifting](lean/PolarHeat/TorusLift.lean), [length preservation](lean/PolarHeat/TorusLength.lean) and nearest representatives prove the exact [distance formula](lean/PolarHeat/TorusDistance.lean) at every pair of points.
* [Torus.volume_law](lean/PolarHeat/TorusVolume.lean) identifies the law of the Fourier construction on every injective chart. [Torus.classical](lean/PolarHeat/TorusClassical.lean) solves the classical Cauchy problem by integrating the [Fourier coefficients](lean/PolarHeat/WaveConvolution.lean), checking the [spatial trace](lean/PolarHeat/WaveEquation.lean) and [continuity up to time zero](lean/PolarHeat/ClosedStrip.lean). The comparison principle identifies every such solution kernel with the metric construction on this realization.
* [ProbabilityVolume](lean/PolarHeat/IntrinsicVolume.lean) uses the square root of the determinant of the metric in each chart and one common normalization. [VolumeUnique](lean/PolarHeat/VolumeUnique.lean) proves uniqueness on a compact space by comparing the chart formulas on a finite cover.
* [HeatKernel](lean/PolarHeat/ClassicalHeat.lean) is the continuous integral kernel of the classical Cauchy problem for all continuous data. The [operator](lean/PolarHeat/IntrinsicLaplacian.lean) is the trace of the covariant Hessian, with the sign of the Euclidean sum of second derivatives. The [maximum principle](lean/PolarHeat/HeatComparison.lean) gives comparison and uniqueness. Lean derives [full support](lean/PolarHeat/HeatSupport.lean), [nonnegativity and unit mass](lean/PolarHeat/HeatUniqueness.lean), the [semigroup law](lean/PolarHeat/ClassicalSemigroup.lean) and [uniqueness across volume choices](lean/PolarHeat/HeatIdentify.lean). Existence, strict positivity and equality to the normalized Gaussian-walk limit remain open in general.
* [Local geodesics](lean/PolarHeat/GeodesicFamily.lean) now follow from smoothness and positivity of a coordinate metric. The proof solves the [integral equation](lean/PolarHeat/SmoothFlow.lean) in the uniform norm, establishes [constant speed](lean/PolarHeat/ConstantSpeed.lean) and the [first variation](lean/PolarHeat/SprayBoundary.lean), and inverts the [endpoint map](lean/PolarHeat/EndpointChart.lean). The resulting [kinetic energy](lean/PolarHeat/NormalCost.lean) is smooth in the endpoints and satisfies the gradient bound needed for minimization. Identification with one half the squared Riemannian distance remains open.
* The covering argument now [derives the midpoint estimates](lean/PolarHeat/DiagonalBridge.lean). The remaining work includes constructing compact heat and off-cut data, proving the covering and decomposition results and identifying the factors. No new assumption on limiting bridge distributions or on the derivative at a cut is used.

## Additional claims in the manuscript

The following items need separate attention even where a weaker conclusion already suffices for classification.

| Part of the manuscript | Verification obligation |
| --- | --- |
| §2 spectrum and rigidity | Derive the invariant eigenspaces, multiplicities and orbit polynomials from the manifold. Extend the analytic sign result to the stated finite combinations of spatial derivatives on a compact manifold. |
| §§3–6 and Appendix A | Connect the comparison domains, root coordinates, lattice alternatives, spectral ties and mixed derivatives to actual symmetric spaces. Exact enumerations supplement the Lean argument. |
| §7 | Classical heat on the quotient is proved. Transport to an arbitrary isometric realization remains open. The metric theorem includes the triangle argument and orthogonal lattice splitting. |
| §§8–10 | Derive the de Rham presentation, deck action, midpoint tests, flat splitting, sphere labels and maximal-flat corollary. The two cut asymptotics in §9 also have a compact-manifold statement beyond their symmetric-space use. |
| §11 | Prove the whole differentiated expansion, including the uniform first spatial derivative of the second-order remainder, the transport formula for the derivative of the coefficient and the cancelling three-plane case in dimension eight. The current two-limit calculation alone does not prove that expansion. |
| §12 | Complete both limits of the time argument and the statement about positive derivatives on an interval at each bad time. |
