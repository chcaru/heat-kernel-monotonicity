/-
Poisson summation at the actual space and turn arguments.
-/
import FirstFoot.DualWave

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {t : ℝ}

theorem dual_exponent (n : ℕ) (ht : 0 < t) (u : ℝ) (j : ℤ) :
    ↑(-t*u^2) + -(π:ℂ)/((t/π:ℝ):ℂ)*(j+I*center n t u)^2 =
      ↑(-(π^2/t)*(freq n j)^2) + xi n j*u := by
  unfold xi freq center
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [show (j:ℂ)+I*(n*I/2 - t*(u:ℂ)/π) = (j-n/2) - I*t*u/π by
    ring_nf; rw [Complex.I_sq]; ring]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem poisson (n : ℕ) (ht : 0 < t) (v y : ℝ) :
    (weight t v : ℂ) * (moment n 0 y t (2*t*v) : ℂ) = dual n 0 0 y t v := by
  let u := y-v
  let a := t/π
  have ha : 0 < a := div_pos ht pi_pos
  have hs := Complex.tsum_exp_neg_quadratic (a := (a:ℂ)) (by rwa [Complex.ofReal_re])
    (center n t u)
  have he : ((a:ℂ)^(1/2 : ℂ)) = (√a:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le]
    norm_num
  rw [he] at hs
  unfold weight moment
  rw [Complex.ofReal_mul,Complex.ofReal_tsum,mul_assoc,← tsum_mul_left]
  simp_rw [original]
  rw [tsum_mul_left,hs]
  have hn : (√a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  rw [← mul_assoc,← mul_assoc,
    show (↑√(t/π):ℂ) * (exp (-t*(y-v)^2):ℂ) * (1/(√a:ℂ)) =
      (exp (-t*(y-v)^2):ℂ) by change (√a:ℂ)*_*(1/_) = _; field_simp]
  rw [← tsum_mul_left,dual]
  refine tsum_congr fun j => ?_
  simp only [term,a,u,pow_zero,one_mul,bell,Complex.ofReal_exp,← Complex.exp_add]
  rw [dual_exponent n ht]

end DualHeat

end
end HeatKernel.FirstFoot
