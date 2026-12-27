/-
A supersolution with an explicit exponential rate in reciprocal time.
-/
import FirstFoot.CoolAccel

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

def ct (t : ℝ) := cosh (t/2) / sinh (t/2)
def q (n : ℕ) := √(3*(n:ℝ))
def coeff (n : ℕ) (t : ℝ) := q n / sinh (t/2)^2
def factor (n : ℕ) (t : ℝ) := exp (-2*q n*ct t)
def model (n : ℕ) (t : ℝ) := t*factor n t
def speed (n : ℕ) (t : ℝ) := factor n t * (1+t*coeff n t)
def second (n : ℕ) (t : ℝ) :=
  factor n t * (t*coeff n t^2 + coeff n t*(2-t*ct t))

variable {t : ℝ} (n : ℕ)

theorem ct_pos (ht : 0 < t) : 0 < ct t :=
  div_pos (cosh_pos _) (sinh_pos_iff.mpr (half_pos ht))

theorem ct_lower (ht : 0 < t) : 2 ≤ t*ct t := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope sinh cosh (half_pos ht)
    (continuous_sinh.continuousOn) (fun u _ => hasDerivAt_sinh u)
  have hs : cosh x ≤ cosh (t/2) := by
    rw [cosh_le_cosh,abs_of_pos hx.1,abs_of_pos (half_pos ht)]
    exact hx.2.le
  rw [sinh_zero,sub_zero,sub_zero] at he
  rw [he,div_le_iff₀ (half_pos ht)] at hs
  rw [ct,← mul_div_assoc,le_div_iff₀ (sinh_pos_iff.mpr (half_pos ht))]
  linarith only [hs]

theorem ct_d (ht : 0 < t) : HasDerivAt ct (-1/(2*sinh (t/2)^2)) t := by
  have hd := (hasDerivAt_id' t).div_const 2
  have hs := sinh_pos_iff.mpr (half_pos ht)
  refine (hd.cosh.fun_div hd.sinh hs.ne').congr_deriv ?_
  field_simp
  linarith only [cosh_sq (t/2)]

theorem coeff_d (ht : 0 < t) :
    HasDerivAt (coeff n) (-(coeff n t*ct t)) t := by
  have hd := ((hasDerivAt_id' t).div_const 2).sinh
  have hs := sinh_pos_iff.mpr (half_pos ht)
  refine ((hasDerivAt_const t (q n)).fun_div (hd.pow 2) (pow_ne_zero _ hs.ne')).congr_deriv ?_
  unfold coeff ct
  norm_num
  field_simp

theorem factor_d (ht : 0 < t) :
    HasDerivAt (factor n) (factor n t*coeff n t) t := by
  refine ((ct_d ht).const_mul (-2*q n)).exp.congr_deriv ?_
  simp only [factor,coeff]
  ring

theorem model_d (ht : 0 < t) : HasDerivAt (model n) (speed n t) t := by
  refine ((hasDerivAt_id' t).fun_mul (factor_d n ht)).congr_deriv ?_
  unfold speed
  ring

theorem speed_d (ht : 0 < t) : HasDerivAt (speed n) (second n t) t := by
  refine ((factor_d n ht).fun_mul
    (((hasDerivAt_id' t).fun_mul (coeff_d n ht)).const_add 1)).congr_deriv ?_
  unfold second
  ring

end Cooling

end
end HeatKernel.FirstFoot
