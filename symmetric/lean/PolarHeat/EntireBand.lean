/-
Entire extension and the square-root spectral bound for one eigenspace.
-/
import PolarHeat.SpectralBand
import PolarHeat.NoPlateau
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Band
variable (B : Band V) (t : ℝ) (v : V)

def wave (z : ℂ) : ℂ :=
  (∑ i ∈ B.modes, (B.c i : ℂ) * Complex.cos ((⟪B.w i,v⟫ : ℂ) * z)) *
    (exp (-B.rate*t) : ℂ)

lemma wave_real (s : ℝ) :
    B.wave t v s = ((B.value (s • v) * exp (-B.rate*t) : ℝ) : ℂ) := by
  simp only [wave,value,real_inner_smul_right,Complex.ofReal_mul,
    Complex.ofReal_sum,Complex.ofReal_cos,mul_comm (s : ℂ)]

lemma wave_smooth : Differentiable ℂ (B.wave t v) := by
  unfold wave
  fun_prop

lemma growth (z : ℂ) : ‖Complex.cos z‖ ≤ exp ‖z‖ := by
  have h (w : ℂ) : ‖Complex.exp (w * Complex.I)‖ ≤ exp ‖w‖ := by
    rw [Complex.norm_exp,exp_le_exp]
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,Complex.norm_I,mul_one])
  rw [Complex.cos,norm_div,Complex.norm_two,div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  have hm := h (-z)
  rw [norm_neg] at hm
  linarith [h z]

omit [InnerProductSpace ℝ V] in
lemma mass_nonneg : 0 ≤ B.mass := sum_nonneg fun i _ => B.positive i

theorem wave_bound (z : ℂ) :
    ‖B.wave t v z‖ ≤ B.mass * exp (-B.rate*t + ‖z‖ * ‖v‖ * √B.rate) := by
  have he (i) : ‖B.w i‖ ≤ √B.rate :=
    (le_sqrt (norm_nonneg _) ((sq_nonneg _).trans (B.bound i))).mpr (B.bound i)
  rw [wave,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,exp_add,
    mul_comm (exp _),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [mass,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (B.positive i)]
  apply mul_le_mul_of_nonneg_left _ (B.positive i)
  refine (growth _).trans (exp_le_exp.mpr ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm (B.w i) v).trans
    (mul_le_mul_of_nonneg_right (he i) (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)

end Band
end
end PolarHeat
