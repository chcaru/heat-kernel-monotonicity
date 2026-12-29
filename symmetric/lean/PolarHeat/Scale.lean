/-
Changing the time unit and applying the two-sided rigidity
criterion with different time scales.
-/
import PolarHeat.Rigidity

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section



namespace HeatSeries

variable {ι κ : Type*} (D : HeatSeries ι) {a : ℝ}

def dilate (ha : 0 < a) : HeatSeries ι where
  rate i := D.rate i * a
  coeff := D.coeff
  nonneg i := mul_nonneg (D.nonneg i) ha.le
  finite R := by simpa only [le_div_iff₀ ha] using D.finite (R / a)
  summable t ht := by
    simpa only [neg_mul, mul_assoc] using D.summable (a * t) (mul_pos ha ht)

lemma dilate_value (ha : 0 < a) (t : ℝ) : (D.dilate ha).value t = D.value (a * t) := by
  simp only [value, dilate, neg_mul, mul_assoc]

theorem inverse_vanishing (F : HeatSeries κ) (ha : 0 < a)
    (h : ∀ t, 0 < t → (D.value t = 0 ↔ F.value (a * t)⁻¹ = 0))
    {S : Set ℝ} (hi : S.Infinite) (hz : ∀ t ∈ S, 0 < t ∧ D.value t = 0) :
    ∀ s, 0 < s → F.value s = 0 := by
  have he : ∀ t, 0 < t → (D.value t = 0 ↔ (F.dilate (inv_pos.mpr ha)).value t⁻¹ = 0) := by
    intro t ht
    rw [F.dilate_value, ← mul_inv]
    exact h t ht
  have H := (F.dilate (inv_pos.mpr ha)).zero_iff.mpr (D.dual_vanishing _ he hi hz)
  intro s hs
  have h0 := H _ (mul_pos ha hs)
  rwa [F.dilate_value, inv_mul_cancel_left₀ ha.ne'] at h0

end HeatSeries
end
end PolarHeat
