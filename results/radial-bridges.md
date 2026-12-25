# Endpoint comparison for radial bridges on compact symmetric spaces

[Paper](../paper/radial-bridges.pdf) · [Source](../paper/radial-bridges.tex) · [Verification program](../verify/check_radial_bridges.py)

## What is being compared

Fix a pole and project to the orbits of the connected isotropy.
The resulting heat kernel U averages over relative positions.
Bridges start and end at specified orbits. If one end is the
pole these are the radial images of ordinary manifold bridges.
With two arbitrary orbits, fixing individual representatives is
a different conditioning.

The following tests are equivalent.

* The compact symmetric space is simply connected with longest
  restricted root multiplicities at least two on each factor.
* Any two radial bridges of the same duration can be coupled with
  distance bounded at each time by the linear interpolation of
  the endpoint distances.
* The operator norm of the mixed derivative of log U in its two
  arguments is at most 1/(2t). Testing along a sequence tending
  to zero on all regular pairs suffices.

In the positive cases, one realization works for all endpoints.
The difference of the two paths is in the corresponding weighted
sum of orbit polytopes of the endpoint differences. The Euclidean
distance bound is strict at interior times if either endpoint changes.
The optimal universal mixed norm bound at given orbit diameter D
is the central derivative on an interval of length D, attained on
the round three-sphere.

This concerns orbit-averaged heat. The paper leaves open Price’s
midpoint inequality for individual points in general.

## The circle

Theorem 6.1 couples all integer winding classes of circular
noncolliding bridges. Lift the ordered angles to the line, continuing
the missing indices cyclically and adding a full turn each period.
Increasing the winding by one moves every coordinate strictly forward
at each interior time in this coupling. Divide those changes by
a full turn times the elapsed fraction of time. The n successive
columns form a positive doubly stochastic matrix. Equation (24)
identifies both limiting matrices even at collisions. The initial
one uses gradients of central translates of orbital heat. The final
one consists of cyclic shifts of the terminal gaps.

## Audit

* Lemma 2.1 uses the matrix cones in the [character paper](character-ratios.md)
  with affine barriers, and the [interval bound](bridge-covariance.md)
  after conjugating the radial kernel. Check the factor of two
  and the scalar Gaussian in the unitary application.
* In Section 3 the stabilizer average removes the singular normal
  terms at an intersection of walls. Section 4 uses a common Brownian
  noise and a dense set of endpoints, then passes to all endpoints
  by a uniform Lipschitz bound. Proposition 4.1 handles singular starts.
* Section 5 excludes a flat direction, a nontrivial finite deck
  action and a longest root of multiplicity one by three separate
  limits. A quotient acting as a mirror can have a convex orbit
  space and still fail the mixed bound.

## Reproduce

Run from the repository root with Python and python-flint 0.9.0.

```powershell
python verify/check_radial_bridges.py
```

The program checks 324 mixed matrices and 324 initial winding
matrices in SU(2)–SU(5). It separates the three exact midpoint cases
in the diameter comparison. Sphere tests give 12 strict upper
bounds and eight failures on the two-sphere and real projective
three-space. The checks use truncated spectral sums with explicit
error terms. They are separate from the proof. The draft is
AI-generated and awaits independent review.
