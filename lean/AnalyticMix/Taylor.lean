/-
A Cauchy estimate for all multilinear coefficients on a ball.
Iterate the first derivative estimate on equally spaced radii, then
use the one-variable Taylor series on each complex line.
-/
import MatrixHeat.Normal
import Mathlib.Analysis.Complex.TaylorSeries

open Finset Filter Real
open scoped Topology ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {M r : ℝ}

def coeff (f : E → ℂ) : FormalMultilinearSeries ℂ E ℂ :=
  fun k => (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k f 0

theorem diagonal_series (h : ContDiff ℂ ∞ f) (z : E) :
    HasSum (fun k => coeff f k (fun _ => z)) (f z) := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight z
  have h1 : L 1 = z := one_smul ℂ z
  have hd : Differentiable ℂ (f ∘ L) := (h.differentiable (by simp)).comp L.differentiable
  have hs := Complex.hasSum_taylorSeries_of_entire hd 0 1
  rw [Function.comp_apply,h1] at hs
  refine hs.congr_fun fun k => ?_
  rw [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right (contDiff_infty.mp h k) _ le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [map_zero,h1,sub_zero,one_pow,one_smul,coeff,smul_apply]

theorem step_estimate (h : ContDiff ℂ ∞ f)
    (hb : ∀ z ∈ closedBall (0:E) r, ‖f z‖ ≤ M)
    {d : ℝ} (hd : 0 < d) (k : ℕ) (x : E) (hx : ‖x‖ + k*d ≤ r) :
    ‖iteratedFDeriv ℂ k f x‖ ≤ M * (2/d)^k := by
  induction k generalizing x with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,mul_one]
    exact hb x (by simpa using hx)
  | succ k ih =>
    have hs (y : E) (hy : dist y x ≤ d) : ‖iteratedFDeriv ℂ k f y‖ ≤ M * (2/d)^k := by
      apply ih
      push_cast at hx
      linarith [norm_sub_norm_le y x,dist_eq_norm_sub y x]
    rw [← norm_fderiv_iteratedFDeriv]
    refine (Complex.norm_fderiv_le_div_of_mapsTo_ball
      (f := iteratedFDeriv ℂ k f) (R₂ := M * (2/d)^k + M * (2/d)^k)
      ((contDiff_infty.mp h (k+1)).differentiable_iteratedFDeriv
        (m := k) (by exact_mod_cast Nat.lt_succ_self k)).differentiableOn ?_ hd).trans (le_of_eq ?_)
    · intro y hy
      rw [mem_closedBall,dist_eq_norm_sub]
      exact (norm_sub_le _ _).trans (add_le_add (hs y (mem_ball.mp hy).le)
        (hs x (by simpa using hd.le)))
    rw [pow_succ]
    ring

def rate (r : ℝ) := 2 * exp 1 / r

theorem rate_pos (hr : 0 < r) : 0 < rate r := by unfold rate; positivity

theorem coeff_bound (h : ContDiff ℂ ∞ f) (hr : 0 < r)
    (hb : ∀ z ∈ closedBall (0:E) r, ‖f z‖ ≤ M) (k : ℕ) :
    ‖coeff f k‖ ≤ M * (rate r)^k := by
  rw [coeff,norm_smul,norm_inv,Complex.norm_natCast]
  by_cases hz : k = 0
  · subst k
    simpa only [Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,norm_iteratedFDeriv_zero,
      pow_zero,mul_one] using hb 0 (mem_closedBall_self hr.le)
  have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hm := (norm_nonneg _).trans (hb 0 (mem_closedBall_self hr.le))
  have hs := step_estimate h hb (div_pos hr hk) k 0 (by
    rw [norm_zero,zero_add,mul_div_cancel₀ r hk.ne'])
  have he : (k:ℝ)^k/k.factorial ≤ exp 1 ^ k := by
    rw [← exp_nat_mul,mul_one]
    exact pow_div_factorial_le_exp _ hk.le k
  calc
    _ ≤ (k.factorial:ℝ)⁻¹ * (M * (2/(r/k))^k) := by gcongr
    _ = (M * (2/r)^k) * ((k:ℝ)^k/k.factorial) := by
      rw [div_div_eq_mul_div,show 2*(k:ℝ)/r=2/r*k by ring,mul_pow]
      ring
    _ ≤ (M * (2/r)^k) * (exp 1 ^ k) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [mul_assoc,← mul_pow,rate]; ring

end
end HeatKernel.FirstFoot.AnalyticMix
