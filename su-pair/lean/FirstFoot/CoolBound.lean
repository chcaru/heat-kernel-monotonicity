/-
The model extends to the collapse time and lies below the force modulus in curvature.
-/
import FirstFoot.CoolModel

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {t : ℝ} (n : ℕ)

theorem model_pos (ht : 0 < t) : 0 < model n t :=
  mul_pos ht (exp_pos _)

theorem model_nonneg (ht : 0 ≤ t) : 0 ≤ model n t :=
  mul_nonneg ht (exp_pos _).le

theorem model_le (ht : 0 ≤ t) : model n t ≤ t := by
  rcases ht.eq_or_lt with h|h
  · simp [← h,model]
  apply mul_le_of_le_one_right ht
  rw [factor, exp_le_one_iff]
  have hp : 0 ≤ q n := sqrt_nonneg _
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num) hp) (ct_pos h).le

theorem model_cont : ContinuousOn (model n) (Set.Ici 0) := by
  intro x hx
  rcases (show 0 ≤ x from hx).eq_or_lt with h|h
  · subst x
    rw [ContinuousWithinAt,show model n 0 = 0 by simp [model]]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      ((eventually_mem_nhdsWithin).mono fun _ ht => model_nonneg n ht)
      ((eventually_mem_nhdsWithin).mono fun _ ht => model_le n ht)
  exact (model_d n h).continuousAt.continuousWithinAt

theorem modulus (ht : 0 < t) : coeff n t ^ 2 ≤ rate n t := by
  have hs := sinh_pos_iff.mpr (half_pos ht)
  rw [coeff,div_pow,q,sq_sqrt (by positivity),rate,stiffness]
  field_simp
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (sinh (t/2)))]

theorem model_bound (ht : 0 < t) : second n t ≤ rate n t * model n t := by
  have he : 0 ≤ coeff n t := by unfold coeff q; positivity
  unfold second model
  rw [← mul_assoc (rate _ _), mul_comm _ (factor n t)]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  linarith only [mul_nonpos_of_nonneg_of_nonpos he (sub_nonpos.mpr (ct_lower ht)),
    mul_le_mul_of_nonneg_left (modulus n ht) ht.le]

end Cooling

end
end HeatKernel.FirstFoot
