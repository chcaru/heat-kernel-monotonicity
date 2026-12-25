# Threshold laws for clusters of angles on SU(n)

[Paper](../paper/su-thresholds.pdf) · [LaTeX](../paper/su-thresholds.tex) · [Interval checks](../verify/check_su_thresholds.py)

## What one threshold measures

Write X = 2π²/t and fix n − 1 turns. The [edge law](../paper/su-order.pdf)
has cumulative probabilities equal to the survival probabilities
of a sequence of real thresholds. The winding index in a heat
coefficient sum and the label of a threshold are different.
The paper uses the sign of the retained turns in the Gaussian
lift. This is the opposite of the sign in the order paper.

At short heat times, keep the scaled offsets of all turns at
bounded X times distance from the angle under study. If these k
offsets converge, the rescaled threshold converges to one of k
laws. Every fixed-degree sequence has such a subsequence after
translation and choice of lifts. Outside angles can approach
the cluster at arbitrary slower rates and can coincide with
one another.

## Proof map

- Theorems 1.1 and 1.2 construct the laws from determinants
  independently of heat. A call is the expected positive part
  of the variable minus a strike. The put reverses the difference.
  The product of one call and the next put is constant. This
  recovers the neighboring laws and a tridiagonal matrix whose
  characteristic polynomial has the offsets as its roots.
- Theorem 2.1 gives a finite sample count. For known k and index,
  any k exact call values at distinct strikes suffice and fewer
  do not. With only a size bound K, 2K − 1 suffice, including
  recovery of the index. Sharpness of the latter count is shown
  for K = 2. Coefficient stability holds through collisions.
  Recovery of the roots can lose a power 1/k. This is a different
  problem from [sampling the original law](../paper/su-recovery.pdf)
  at fixed positive time.
- Sections 3–4 prove convergence of calls, derivatives and the
  associated two-point limit for the integer law. The argument
  isolates the two dominant terms of the retained series and
  then the three leading terms after a turn is added. Proposition
  4.2 transfers a profile to every later center, with amplitude
  determined by the ratio of the two positive zero moduli.
- Section 5 gives the rare-event measure, the logarithmic variance
  with its finite part and the leading higher moments. For a
  singleton cluster on SU(3), take the angle gap in turns equal
  to D/X. At D = log log X + 2 log log log X + η the scaled law
  converges to the sum of two independent standard logistic
  variables. Its variance converges to 2π²/3 + 2 exp(−η).
  The extra variance comes from rare excursions. There is also
  an exact extremum theorem for sufficiently short times, with
  no numerical time cutoff.
- Sections 6–7 separate eventual monotonicity of the density
  from eventual log concavity. The latter always fails in both
  tails. In each fixed degree, at sufficiently long heat times
  the density has exactly one critical point. At sufficiently short
  times it has infinitely many strict local maxima in each tail.

## Reproduce the checks

From the repository root with Python 3.12 and python-flint 0.9.0, run

```text
python verify/check_su_thresholds.py
```

The program uses Arb balls at 720 bits. It checks 25 reconstructed
spectra, 611 density calculations, 468 divided-difference minors
and 42 price Jacobians. It separately expands the original winding
determinant and certifies 68 zero brackets by dominance and signs.
The finite-time comparisons include 726 local and translated call
profiles, 170 profiles at the atom, 116 evaluations between centers,
five isolated examples, eight tail signs and 16 long-time checks.
The paper gives the truncation bounds. These finite comparisons test
the formulas. The theorems use analytic arguments and have no Lean
verification in this draft.

## Related sources

The minor computation uses [Ishikawa, Okada, Tagawa and Zeng](https://arxiv.org/abs/math/0411280).
The orbital integral uses [Leake and Vishnoi](https://arxiv.org/abs/2004.07403).
For the finite Toda sign convention see [Kodama and Shipman](https://arxiv.org/abs/1802.02128).
For coincident offsets the [tilted beta comparison](../paper/beta-schwarz.pdf)
gives the crossing count used in Section 4.
