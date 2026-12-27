/-
The turn derivative of the log determinant at w = 1 has a finite exact limit.
-/
import FirstFoot.SlopeCofactor

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {m : ℕ} {y : ℝ}

def bulk (m : ℕ) (y t : ℝ) :=
  (bank m m y 2).tangent.eval t 0 / (bank m m y 1).eval t 0

theorem base_match (m : ℕ) (y : ℝ) : Matches (bank m m y 1) (sites m y 1) :=
  bank_column m m y 1

theorem tangent_match (m : ℕ) (y : ℝ) :
    Matches (bank m m y 2).tangent (extra m y 1) := by
  intro t x k j
  change (bank m m y 2).p t x k ((Fin.succ (0:Fin (m+1))).succAbove j) = _
  rw [bank_column]
  cases j using Fin.cases
  · rw [Fin.succAbove_succ_self]
    rfl
  next j =>
    rw [Fin.succ_succAbove_succ,Fin.succAbove_zero]
    simp only [sites,extra,Fin.cons_succ]
    rfl

theorem bulk_limit (m : ℕ) (hy : 0 < y) (hu : y < 1) :
    Tendsto (bulk m y) (𝓝[>] (0:ℝ)) (𝓝 (offset m y)) := by
  have hn := leading_nonzero m 1 (rotor_ne hy hu)
  have h := (determinant_limit (extra m y 1)).div (determinant_limit (sites m y 1)) hn
  rw [leading_ratio m hy hu,mul_div_cancel_right₀ _ hn] at h
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h
  rw [Complex.ofReal_re] at hr
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp := Set.mem_Ioi.mp ht
  change ((interpolated (extra m y 1) t 0).det / (interpolated (sites m y 1) t 0).det).re = _
  rw [identify (tangent_match m y) hp,identify (base_match m y) hp,
    mul_div_mul_left _ _ (multiplier_ne (m+1) hp),← Complex.ofReal_div,Complex.ofReal_re]
  rfl

end SlopeLimit

end
end HeatKernel.FirstFoot
