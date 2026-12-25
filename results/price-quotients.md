# Four-point heat inequalities on central quotients

[Paper](../paper/price-quotients.pdf) · [Source](../paper/price-quotients.tex) · [Reproduction code](../verify/check_price_quotients.py) · [Simple groups and explicit bounds](price-groups.md)

## Scope

For all sufficiently large t the four-point inequality of
[Price, equation (2)](https://arxiv.org/pdf/1612.07306#page=7)
holds simultaneously for every pair of displacements on the
following compact connected groups with bi-invariant metrics.

* Every semisimple group, including quotients coupling arbitrarily
  many simple factors.
* Every group with one-dimensional connected center, including U(n).
* In higher center dimension, every metric for which no two nonzero
  torus frequencies are orthogonal. This holds for almost every
  choice of the central metric.

The starting time can depend on the group and metric. The theorem
does not give the full positive time range. The paper also leaves
open the case of a higher-dimensional center with orthogonal
frequencies coupled to simple factors. The result of
[Regev and Stephens-Davidowitz](https://arxiv.org/abs/1502.04796)
covers flat tori for every metric and time.

For the stated groups, first split the finite central subgroup over
as many disjoint sets of factors as possible. Equality holds exactly
when the two displacements are on disjoint blocks. This gives a
sharp Hessian bound for positive heat solutions. The form at the
identity can have different eigenvalues in different directions.

## What drives the estimate

Normalize the irreducible characters to value one at the identity.
For each character its four-point difference is a squared matrix
norm. Theorem 2.1 says that for log heat the sum over just the
representations that admit no splitting over disjoint supports
gives the leading expression with exponentially small relative
error, uniformly up to the equality set.

Proposition 3.1 uses a real tensor product to lower the Casimir at
an intersection of supports. Lemma 4.1 propagates this estimate
down chains. The partition argument of Section 5 uses two disjoint
paths to keep the total cost within the original Casimir. Sampling
eigenvalue pairs with squared overlaps takes care of noncommuting
points. Section 6 treats the cancellations when several partitions
give the same representation.

On r copies of SU(2) divided by the subgroup changing an even
number of signs, take the two displacements on separate factors.
The first term of the logarithmic comparison has energy 3r/2.
A term of energy 8 from the additive comparison cancels when
r ≥ 6. This rules out using a fixed low energy cutoff independent
of the number of factors for this family.

## Independent checks

From the repository root with Python 3.12 run

```
python -m pip install python-flint==0.9.0
python verify/check_price_quotients.py
```

The partition tests use exact integers and finite characters on
products of cyclic groups. For each selected labeling of total
charge zero the program checks the partition identity and vanishing
of the coefficient for disconnected labelings. It deletes vertices
in each pair of distinct atomic partitions and checks connectivity.
It also computes minimum path costs independently by shortest paths
for site marks and phase marks.

| Test | Count |
| --- | ---: |
| Admissible labelings | 1,970 |
| Connected | 1,364 |
| Disconnected | 606 |
| More than one atomic partition among connected cases | 1,228 |
| Most partitions in one tested case | 280 |
| Vertex deletions | 1,571,928 |
| Ordered mark comparisons | 145,349 |

The heat checks average the full covering kernel over the central
subgroup and compare the logarithmic difference with the predicted
sum. The calculation uses 720-bit real balls, unit quaternion
coordinates on SU(2), trigonometric recurrence on the circle and
geometric majorants for omitted tails. Inputs include displacements
on separate sites, noncommuting matrices, central elements and
points close to the identity.

All 240 comparisons at t = 3, 6, 12 gave strictly positive values,
120 on semisimple groups and 120 with a circle. At t = 12 the
largest observed relative discrepancies from Theorem 2.1 were
below 2.02 × 10⁻¹⁰ and 1.23 × 10⁻⁵ respectively. For the even sign
subgroup in Section 7 the relative discrepancies from (21) at
r = 6 and r = 8 were below 1.3 × 10⁻¹⁹. The code uses the
first and last sites in place of the first two by symmetry.

These checks are independent of the analytic proof. They do not
establish a uniform time threshold. The paper awaits independent
review.
