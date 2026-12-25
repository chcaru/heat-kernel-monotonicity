/-
Charge one pair against an earlier kernel drop.
-/
import FirstFoot.DropDecay
import FirstFoot.BlockPrice

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace RatioKernel

open BlockCost

def portion (K : ℝ → ℝ) (a b c : ℝ) :=
  (K a-K b)/(lineKernel a-lineKernel b) * lineKernel c

variable {T a b c d : ℝ} {K : ℝ → ℝ} (hk : RatioKernel T K)
include hk

theorem portion_nonneg (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ T) (c : ℝ) :
    0 ≤ portion K a b c :=
  mul_nonneg (div_nonneg (hk.positive ha hab ht).le
    (sub_pos.mpr (LineDrop.strict ha hab)).le) (LineDrop.pos c).le

theorem adverse (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (ht : d ≤ T) :
    K c-K d ≤ portion K a b c*Pressure.loss (d-c) := by
  rw [portion,mul_assoc]
  exact hk.drop ha hab hbc hcd ht

theorem portion_cost {r : ℕ} {δ B ν z : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ T) (hc : b+r*(b-a) ≤ c)
    (hz : z = exp (-(b-a))) (hδ : 0 ≤ δ)
    (hB : Pressure.loss δ*(4*z/(1-z)^2) ≤ B*charge ν z) :
    portion K a b c*Pressure.loss δ ≤ (K a-K b)*B*charge ν z*weight z r := by
  have h₀ := sub_pos.mpr (LineDrop.strict ha hab)
  have h₁ := hk.positive ha hab ht
  subst z
  have he := mul_le_mul_of_nonneg_left (LineDrop.ratio_bound ha hab hc)
    (div_pos h₁ h₀).le
  unfold portion
  apply le_trans (mul_le_mul_of_nonneg_right he (Pressure.loss_nonneg hδ))
  rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ h₀.ne']
  linarith only [mul_le_mul_of_nonneg_left hB
    (mul_nonneg h₁.le (weight_nonneg (exp_pos (-(b-a))).le r))]

end RatioKernel

end
end HeatKernel.FirstFoot
