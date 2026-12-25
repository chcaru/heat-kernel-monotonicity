# Equality on flat tori and entropy at matched covariances

[Paper](../paper/gaussian-heat.pdf) · [Source](../paper/gaussian-heat.tex) · [Numerical checks](../verify/check_gaussian_heat.py) · [Graph checks](../verify/check_gaussian_graphs.py)

## Statements

* On any flat torus, at every positive time, let L be the average
  of log heat at x+y and x−y minus log heat at x and y plus log
  heat at zero. Its nonnegativity is due to [Regev and
  Stephens-Davidowitz](https://arxiv.org/abs/1502.04796). Theorem
  1.1 bounds L from both sides by positive multiples of
  ∑ d(0,xᵢ)² d(0,yᵢ)² over indecomposable orthogonal factors. The
  constants are uniform on compact positive time intervals.
  Equality holds exactly for disjoint supports in those factors.
* On the integer lattice give m mass proportional to exp(−mᵀQm/2).
  The covariance S differs from Q⁻¹. Each S > 0 gives a unique
  Q > 0 and the law p(S) of maximum entropy at mean zero and
  covariance S. For distinct S,T Theorem 1.2 gives
  KL(p(S) ‖ p(T)) < KL(N(0,S) ‖ N(0,T)).
  On compact subsets of positive definite matrices the difference
  is bounded below by c ‖S−T‖⁴. At an indecomposable law it has a
  local quadratic lower bound. The fourth power is optimal near
  every product law. For a common half-integer mean the inequality
  can reverse even in dimension one.
* Corollary 7.1 bounds total correlation by the Gaussian value at
  the same covariance. At two independent scalar coordinates the
  first difference for small correlation ρ is k₁ k₂ ρ⁴/24, where
  kᵢ are the two excess kurtoses at independence. Theorem 8.1
  determines the first terms of the **divergence gap** involving
  any prescribed set of k coordinates. They occur in degree 2k.
  The theorem uses maximum entropy at each submatrix. A marginal
  of the joint law can differ from that maximum entropy law.

## Proof outline

The two vectors in the heat Cauchy–Schwarz argument are second
order theta functions. The classical Kummer embedding separates
points up to sign on each indecomposable factor. A compression of
an integral orthogonal projection relates the polarized complex
torus to the original metric. The tangent space of the quotient
by sign at the origin detects every symmetric two-tensor.

For two independent copies X,Y the variables X+Y and X−Y are
independent conditional on their common parity. This expresses
the fourth cumulant on quadratic forms as a Gram matrix. Its
nullspace consists of the forms with zero diagonal blocks in
product coordinates. The entropy difference has a Hessian
given by two squares. In a null direction the second variation
of the square roots of the parity probabilities is nonzero.
Integration gives the strict divergence comparison and the
quartic bound. A Gaussian change of density and an expansion
in Hermite polynomials then give the graph coefficients.

## Reproduction

Run from the repository root with Python 3.12 and python-flint 0.9.0.

```powershell
python verify/check_gaussian_heat.py
python verify/check_gaussian_graphs.py
```

The first script uses Arb at 384 bits. It sums on cubes and
includes the omitted tails by a geometric bound on shells for
moments through degree four. For each marginal entropy it
bounds the omitted contribution by the mass and the absolute
weighted log masses of the omitted joint terms.

* 54 fourth-cumulant entries agree with the conditional parity
  formula. Four checks cover positive definiteness and predicted
  kernels, including a product in a sheared basis.
* 15 heat comparisons include four equalities on that sheared
  product and three tests approaching both axes together.
* All 30 centered KL comparisons are strict. The smallest tested
  gap exceeds 0.00226. All six examples on a half-translate go
  in the other direction.
* With diagonal precisions (4,5) or (4,5,6) and each off-diagonal
  entry 2⁻²⁰, the relative difference of the total correlation gap
  from its leading sum is below 4.1 × 10⁻¹³. This test computes
  marginal entropies directly.

The second script solves the exponential tilt equations as
truncated series. The independent calculation uses no graph
restriction. Inclusion–exclusion over coordinate subsets isolates
the terms using every coordinate. It compares their sum with the
formula from four-regular multigraphs passing every cut.

* 20 rational polynomial tests use finite symmetric three-point
  product measures on two through five coordinates as algebraic
  fixtures. There are 1, 1, 6 and 73 admissible labeled graphs.
* A separate test uses moments of the actual one-dimensional
  lattice Gaussians with precisions 4 through 3+d, including
  tail bounds. For d = 2, 3, 4, 5 the residual balls through
  degrees 4, 6, 8, 10 all contain zero with absolute upper
  bounds below 10⁻⁷⁵. These are comparisons along specified
  correlation directions. They leave individual multivariate
  coefficients to the proof.

The paper uses analytic proofs, including the classical
[Kummer embedding](https://arxiv.org/pdf/1806.00267#page=2).
The computations are regression checks. There is no Lean
formalization of this paper or claim of independent review.
