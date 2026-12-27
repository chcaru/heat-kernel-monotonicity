/-
From one line drop to any later distance separated by at least r additional gaps.
-/
import FirstFoot.DropTransfer
import FirstFoot.ProjectionScalar

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace LineDrop

open BlockCost

variable {a b c g : ℝ} {r : ℕ}

theorem later (hb₀ : 0 ≤ b) (hb : g ≤ b) (hbc : b+r*g ≤ c) :
    lineKernel c ≤ lineKernel b * weight (exp (-g)) r := by
  by_cases hr : r = 0
  · rw [hr] at hbc ⊢
    simp only [Nat.cast_zero,zero_mul,add_zero] at hbc
    simp only [weight,if_true,mul_one]
    exact le_of_eq_or_lt (by
      rcases hbc.eq_or_lt with e|h
      · exact Or.inl (by rw [e])
      · exact Or.inr (strict hb₀ h))
  have he : exp (-c) ≤ exp (-b)*exp (-g)^r := by
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    linarith only [hbc]
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+exp (-b))
    (add_le_add le_rfl (exp_le_exp.mpr (neg_le_neg hb))) 2
  rw [weight,if_neg hr,← Circle.k_one c]
  apply (Circle.k_exp c).trans
  calc
    _ ≤ 2*exp (-b)*exp (-g)^r := by linarith only [he]
    _ = lineKernel b * ((1+exp (-b))^2*exp (-g)^r) := by
      rw [value]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₁ (by positivity)) (pos b).le

theorem ratio_bound (ha : 0 ≤ a) (hab : a < b) (hbc : b+r*(b-a) ≤ c) :
    lineKernel c ≤ (lineKernel a-lineKernel b)*
      (4*exp (-(b-a))/(1-exp (-(b-a)))^2)*weight (exp (-(b-a))) r := by
  have hf := first ha (sub_pos.mpr hab)
  rw [add_sub_cancel] at hf
  exact (later (ha.trans hab.le) (by linarith only [ha] : b-a ≤ b) hbc).trans
    (mul_le_mul_of_nonneg_right hf (weight_nonneg (exp_pos _).le _))

end LineDrop

end
end HeatKernel.FirstFoot
