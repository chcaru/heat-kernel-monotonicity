# Heat peaks on a positive fraction of the center of SU(n)

[Paper](../paper/su-linear.pdf) · [Source](../paper/su-linear.tex) · [Checks](../verify/audit_su_linear.py) · [Earlier range](su-peaks.md)

Use generator Δ and the trace metric −tr(XY). Put zₖ = exp(2πik/n) I,
b = nt and a = 1/t. Inversion interchanges k and n−k.

## What is proved

- For some absolute ε > 0 and 1 ≤ k ≤ εn, the time derivative
  at zₖ changes sign exactly once, from positive to negative.
  The second time derivative there is strictly negative. For k = o(n)
  the peak time is asymptotic to 2π²k/n². The relative error bound
  is O((k/n) log(en/k)).
- Spatially zₖ is a strict local minimum before its peak and a strict
  local maximum afterwards. The proof leaves the geometry at the
  exact peak and the order between peaks open beyond the smaller
  range in the [successive peaks draft](su-peaks.md).
- Theorem 2.2 gives an inverse-time inequality on simply connected
  compact semisimple Lie groups. At zₖ on SU(n), put N = n²−1,
  d = k(n−k), u = 3+6d/N and b± = u ± √(u²−12π²d/N).
  If these roots are real and 1 ≤ k ≤ n/2, there is exactly one
  critical time in 0 < b ≤ b₊ and it has b < b₋. At k = 1 this
  applies from n = 8. The [previous calculation](su-center.md)
  treats later times in bounded degrees as well.

No numerical ε or onset in degree is asserted. The all-time
analytic proof of spatial failure for n ≥ 4 [uses cases](su-uniform.md).
A single structural proof of the [fixed edge sign](su-fixed.md)
in every degree is still open.

## Points to verify

1. In the bridge formula keep the inward displacement fixed in
   the slope variable. Each vanishing root factor contributes
   a power of 1/a. At bounded b use the marked lattice move
   and a secant estimate in a.
2. The [zero theorem](../paper/su-n-heat-kernel.pdf) (Theorem 11.1)
   gives the Bernoulli variables. The shifted determinant identity
   uses both neighboring sizes on the same lattice. Two evaluations
   give four parity factors in the preliminary curvature estimate.
3. Use the two Gaussian terms in the strip, including near zeros
   of the parity ratio. The mixed difference estimate in Section 4
   controls a mean over neighboring sizes. In Lemma 5.1 the square
   of a purely imaginary difference supplies the one-sided sign
   needed to return to size n.
4. In Section 6 the tilt puts k at the mean. The relative error
   after Fourier extraction is O(b³ᐟ² exp(b/4) log(2n)/n). It tends
   to zero uniformly up to b = 3 log n, where the spectral tail
   argument takes over.

## Reproduction

With Python 3.12 and python-flint 0.9.0, from the repository root run

```
python verify/audit_su_linear.py
python verify/audit_su_peaks.py
```

The first script checks 180 identities by summing on finite lattices
with real and complex shifts. It samples 150 normalized slopes across
degrees 4–10 and reconstructs tilted series from the Hermite expansion
in degrees 12 and 20. It reports discrepancies for the parity,
determinant ratio and energy. The second script compares the Hermite
calculation with character sums. There is no rigorous tail control
in these diagnostics. The proofs are analytic and do not use them.
