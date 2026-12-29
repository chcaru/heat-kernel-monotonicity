# What the Lean statements require

See the [manifold verification ledger](MANIFOLD.md) for the classical heat equation and the status of the four public targets.

The development branch includes new proofs beyond the [v1.0 checkpoint](https://github.com/chcaru/heat-kernel-monotonicity/releases/tag/classification-v1.0). [Read the statements](lean/ClassificationStatement.lean) alongside [Appendix B](paper/classification.pdf#page=22). Check their arguments as well as the axioms reported by the kernel. An implication proved with only the ordinary Lean axioms can still require significant geometric and analytic hypotheses.

## The objects in the statements

A [segment](lean/PolarHeat/Segment.lean) has distances proportional to parameter differences on the whole closed unit interval. Its values outside that interval are unrestricted. The asserted positive endpoint derivative implies a positive left derivative there. The same segment works at all sufficiently late times. There is no claim of a uniform interval of increase in the segment parameter. [Good times](lean/PolarHeat/TimeQuantifiers.lean) are positive, and require nonincrease on *all* these segments simultaneously. Strict decrease compares every two ordered parameter values on a nonconstant segment.

[Canonical](lean/PolarHeat/Canonical.lean) uses [Walk.Heat](lean/PolarHeat/WalkKernel.lean) with the Borel measurable space. The probability measure has full support and a center-independent Gaussian normalizing factor. At fixed time one iterates the normalized Gaussian step, tests against a fixed normalized Gaussian near the target, then lets the width of that test tend to zero. The step has exponent −distance²/(4h). The order of those limits matters. The kernel is unique at positive times. The paper explains the classical heat-flow identification. There is no global manifold Laplace–Beltrami operator in the definition.

## Theorem 1.3, arbitrary flat tori

[Torus.quotient](lean/PolarHeat/TorusTheorem.lean) constructs the Riemannian quotient and proves the result for its classical heat kernels. [Torus.classical](lean/PolarHeat/TorusClassical.lean) and the [identification theorem](lean/PolarHeat/HeatIdentify.lean) connect this statement to the metric construction below. [torus_all](lean/PolarHeat/TorusClaim.lean) proves Theorem 1.3 for every isometric smooth symmetric realization with the conventional heat operator. This includes the injective time sequence and a fixed geodesic defined on the real line. The [ledger](MANIFOLD.md) details the transfer.

[flat_complete](lean/PolarHeat/FlatFailure.lean) assumes exactly a finite-dimensional real inner product space, a discrete integer submodule and full lattice rank. The space is the metric quotient by the lattice. [FlatList](lean/PolarHeat/Blocks.lean) uses orthogonal integral splittings, with the empty sum allowed. Its three blocks have the Gram data of a line, A₂ and D₄ with arbitrary scales.

* [FlatLaw.exists_intrinsic](lean/PolarHeat/FlatIntrinsic.lean) supplies a positive kernel and the positive rescaling relating it to the Gaussian periodization. [The kernel laws](lean/PolarHeat/FlatWalkKernel.lean) and [physical spectrum](lean/PolarHeat/FlatBandLaw.lean) make this a construction.
* The [order theorem](lean/PolarHeat/FlatTheorem.lean) and [fixed-rise argument](lean/PolarHeat/FlatAlternative.lean) use different directions of the classification. The latter begins with the [triangle constraint](lean/PolarHeat/FlatRay.lean), builds simple shortest vectors, treats the possible connected shapes and descends in dimension by orthogonal splitting. No ADE classification theorem or first-term sign is a hypothesis on the lattice.
* The theorem gives all four equivalent conditions as well as finite exceptional times and a fixed segment for excluded lattices. This part has no curved-space hypotheses.

## Theorems 1.1, 1.2 and 12.1

The formal result for the general case starts with a compact metric space and a [MetricRoots](lean/PolarHeat/MetricRoots.lean) structure. [SymmetricInputs.classify](lean/PolarHeat/SymmetricInputs.lean) assumes the additional inputs in that file. It proves existence of a canonical kernel and the equivalence for every such kernel. [SpaceList](lean/PolarHeat/SpaceList.lean) means a finite metric product of flat pieces, equal round pairs modulo simultaneous antipodes and spaces admitting listed Cartan data. [Cartan.Listed](lean/PolarHeat/IrreducibleTable.lean) tests the coordinate family and the actual period lattice. Matching these data with the global forms in Table 1 uses symmetric-space structure theory.

The excluded irreducible statement [BlockInputs.failure](lean/PolarHeat/SymmetricInputs.lean) assumes the block data, simple positive roots, nonzero axes and regular analysis. Its conclusion combines finiteness with one fixed rising segment. The global theorem makes no fixed-segment assertion for arbitrary coupled quotients.

### 1. Providing the geometry

The following are inputs to construct on an actual space.

* [LocalFlats](lean/PolarHeat/LocalFlats.lean) supplies local metric flat charts, short uniqueness, joining segments, periods and the overlap condition. The distinguished flat has a [complete family of translates](lean/PolarHeat/ManyPaths.lean), [point symmetries](lean/PolarHeat/Symmetry.lean) and root rotations. [RadialMetric](lean/PolarHeat/RadialMetric.lean) supplies a tangent model, radial endpoint map, local openness at regular vectors, the Jacobi quadratic estimate and conjugacy of flats. Root multiplicity mass is invariant under the linear Weyl reflections. The positive list has no repeats up to sign or zero axes.
* Lean derives discreteness, [the two period inclusions and affine wall derivatives](lean/PolarHeat/PeriodSandwich.lean), and the correspondence between the [nearest cell and minimizing segments](lean/PolarHeat/MetricTransfer.lean). In particular, the top-level theorem no longer assumes the period inclusions separately.
* [RegularAnalysis](lean/PolarHeat/RegularAnalysis.lean) and the round-pair coordinate identification are required on **every** metric product factor, including the space itself. The analysis obligation ranges over every such polar presentation with central periods. To apply this approach to manifolds one must justify that quantifier or specialize the argument to geometrically constructed charts.

### 2. Heat on regular charts

[CompactHeat](lean/PolarHeat/RegularAnalysis.lean) requires an invariant probability law, a positive continuous conservative semigroup, a finite-dimensional eigenspace resolution with the [Dirichlet identities](lean/PolarHeat/DirichletMotion.lean) and [real levels](lean/PolarHeat/HeatInvariance.lean), isometry invariance, a diagonal power asymptotic, a scalar Gaussian upper bound and a local C² extension of the corrected logarithm. [CoordinateHeat](lean/PolarHeat/CoordinateHeat.lean) is the heat equation in orbit coordinates with Euclidean radial block, angular inverse metric and a volume density restricting to the sine product. The existence of these coordinates and validity of the equation are inputs.

The code proves the [quadratic correction and doubling bounds](lean/PolarHeat/GaussianInput.lean), convergence of the walk, the [radial operator reduction](lean/PolarHeat/SplitDivergence.lean), [near-pole control](lean/PolarHeat/PoleExtension.lean), [off-pole slope decay](lean/PolarHeat/OffPoleSlope.lean), spectral regularity and the consequences for order. [JetBarrier](lean/PolarHeat/JetBarrier.lean) and [JetDecay](lean/PolarHeat/JetDecay.lean) recover the full exponential rate for every fixed spatial derivative on the flat. Section 8 gives a separate interpolation proof.

### 3. Covers and splitting

[CoverInputs](lean/PolarHeat/RegularCover.lean) applies to the compact product cover when the periods differ and to a nontrivial central quotient of an irreducible block. The required data are a [polar covering](lean/PolarHeat/PolarCover.lean), the regular heat data upstairs and [off-cut jets](lean/PolarHeat/SheetRegular.lean) in open nearest cells. [The normalization](lean/PolarHeat/SheetNormalization.lean) can always be replaced by the reciprocal diagonal kernel.

[LaplaceData.bridge](lean/PolarHeat/DiagonalBridge.lean) now proves the midpoint estimates, including the derivative limit with a varying source. Its proof uses only the upstairs metric and root data, the compact spectral and heat hypotheses and the expansion at the diagonal. It does not use the off-cut jets.

* The positive spectral expansion gives a four-point bound on heat kernel values. Scaling the configuration down by successive midpoint operations yields [a metric bound on the excess energy](lean/PolarHeat/MidpointGap.lean). Combining it with [small-ball volume](lean/PolarHeat/LocalMass.lean) and bisection gives a [uniform Gaussian lower bound](lean/PolarHeat/GlobalLower.lean) on all pairs.
* At a regular axis, [reflection](lean/PolarHeat/AxisAlternative.lean) either contracts transverse displacement or brings the observation close to a flat. [Iteration](lean/PolarHeat/InvariantSlope.lean) and [source continuity](lean/PolarHeat/PairVelocity.lean) transfer small radial derivatives to arbitrary directions. Applied to differences of the scaled log kernel at two times, this gives the [joint limit near the diagonal](lean/PolarHeat/NearJoint.lean).
* [Matching upper and lower supports](lean/PolarHeat/MidpointSupport.lean) allow differentiation of squared distance at a half segment. [Moving-source averaging](lean/PolarHeat/MovingLog.lean) and [induction on length](lean/PolarHeat/ExtendJoint.lean) extend the log derivative limit to all minimizing midpoints, including when there are many.

[Mixed spectral coefficients](lean/PolarHeat/SourceBand.lean) bound the sum of the absolute coefficients for a source anywhere in the space by two diagonal heat values. [SourceDecay](lean/PolarHeat/SourceDecay.lean) uses a time-dependent scalar weight to recover the full exponential rate for each fixed spatial derivative along the flat, uniformly over all sources. [SourceJoint](lean/PolarHeat/SourceJoint.lean) proves joint continuity of the path derivative by uniform convergence of difference quotients. [The resulting path estimates](lean/PolarHeat/SourceBridge.lean) justify differentiating the midpoint integral under the compact heat hypotheses.

Lean derives the covering kernel formula, the estimates for distant translated sheets, the comparisons at cuts, and [period separation](lean/PolarHeat/SplitNecessity.lean). For the resulting period decomposition one must still provide the [upstairs product and covering action](lean/PolarHeat/SymmetricCover.lean) and [slice labels](lean/PolarHeat/SymmetricInputs.lean). These identify Euclidean slices, round pairs and irreducible blocks, with the Cartan tables and their multiplicities. The quotient product and its classification then follow. The de Rham and Cartan structure theorems themselves are outside this development.

### 4. Small times at a singular face

For an excluded block with coroot periods, [Cartan.Edge](lean/PolarHeat/IrreducibleTable.lean) specifies the local input at a selected perpendicular foot. [Face.LocalModel](lean/PolarHeat/SingularTest.lean) requires off-cut limits along the interior ray, a conjugation and cutoff, a weighted cone measure with its identities, initial and tail estimates, a [weak heat equation and transport law](lean/PolarHeat/WeakEquation.lean) and control of the error on an annulus. In the cancelling B₃ case [InteriorCorrection](lean/PolarHeat/GrassmannianTest.lean) also requires the interior first-order expansion with a coefficient satisfying the transport equation. The multiplicity constraint is explicit in [Range](lean/PolarHeat/SignedCases.lean).

The checked argument deduces early nonvanishing with a two-limit estimate. It does not assert a sign in the input or require a derivative limit at the singular point. Constructing the complete patch from smooth manifold data remains open in Lean. The written proof obtains the stronger differentiated expansion in Lemma 11.1. The small-time cancellation in ℝ⁸ is distinct from the spectral tie in ℝ⁹.
