/-
Move the line estimate between disjoint intervals. Equality of the two inner endpoints is allowed.
-/
import FirstFoot.LineDrop

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace RatioKernel

variable {T a b c d : ℝ} {K : ℝ → ℝ} (hk : RatioKernel T K)
include hk

theorem positive (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ T) :
    0 < K a-K b :=
  sub_pos.mpr (hk.strict ⟨ha,hab.le.trans ht⟩ ⟨ha.trans hab.le,ht⟩ hab)

theorem secant (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (ht : c ≤ T) :
    (K b-K c)/(lineKernel b-lineKernel c) ≤
    (K a-K b)/(lineKernel a-lineKernel b) := by
  have h₁ := sub_pos.mpr (LineDrop.strict ha hab)
  have h₂ := sub_pos.mpr (LineDrop.strict (ha.trans hab.le) hbc)
  have he := hk.ratio a b c ha hab hbc ht
  rw [div_le_div_iff₀ (hk.positive ha hab (hbc.le.trans ht)) h₁] at he
  rw [div_le_div_iff₀ h₂ h₁]
  linarith only [he]

theorem disjoint (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (ht : d ≤ T) :
    (K c-K d)/(lineKernel c-lineKernel d) ≤
    (K a-K b)/(lineKernel a-lineKernel b) := by
  rcases hbc.eq_or_lt with rfl|h
  · exact hk.secant ha hab hcd ht
  exact (hk.secant (ha.trans hab.le) h hcd ht).trans (hk.secant ha hab h (hcd.le.trans ht))

theorem drop (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (ht : d ≤ T) :
    K c-K d ≤ (K a-K b)/(lineKernel a-lineKernel b)*
      (lineKernel c*Pressure.loss (d-c)) := by
  have hc := (ha.trans hab.le).trans hbc
  have hh := sub_pos.mpr (LineDrop.strict hc hcd)
  have hu := (div_le_iff₀ hh).mp (hk.disjoint ha hab hbc hcd ht)
  exact hu.trans (mul_le_mul_of_nonneg_left (LineDrop.loss hcd.le le_rfl)
    (div_nonneg (hk.positive ha hab (hbc.trans (hcd.le.trans ht))).le
      (sub_pos.mpr (LineDrop.strict ha hab)).le))

end RatioKernel

end
end HeatKernel.FirstFoot
