/-
For a single pair, sum the charges assigned to the relevant layers.
-/
import FirstFoot.LayerAllocation
import FirstFoot.LayerTriangle

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace Layers

open BlockCost RatioKernel

variable {h i : ℕ} {δ R B ν Z : ℕ → ℝ} {K : ℝ → ℝ} {T c d : ℝ}

theorem loss_drop (hk : RatioKernel T K) (hi : i < h)
    (ht : c ≤ T) (hd : |d| ≤ T) (hc : -d ≤ c)
    (hδ : ∀ k ∈ Ico i h, 0 ≤ δ k) (hs : d-c ≤ ∑ k ∈ Ico i h,δ k)
    (hr : ∀ k ∈ Ico i h, 0 ≤ R (k+1) ∧ R (k+1) < R k ∧ R k ≤ c) :
    K c-K d ≤ ∑ k ∈ Ico i h, portion K (R (k+1)) (R k) c * Pressure.loss (δ k) := by
  have hp (k) (he : k ∈ Ico i h) : 0 ≤ portion K (R (k+1)) (R k) c := by
    obtain ⟨h₁,h₂,h₃⟩ := hr k he
    exact hk.portion_nonneg h₁ h₂ (h₃.trans ht) c
  rcases lt_or_ge c d with hu|hu
  · refine Pressure.allocate (nonempty_Ico.mpr hi) hδ hp hs ?_
    intro k he
    obtain ⟨h₁,h₂,h₃⟩ := hr k he
    exact hk.adverse h₁ h₂ h₃ hu ((le_abs_self _).trans hd)
  have hv : |d| ≤ c := abs_le.mpr ⟨by linarith only [hc],hu⟩
  have he : K d = K |d| := by
    rcases le_total 0 d with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,hk.even]
  rw [he]
  exact le_trans (sub_nonpos.mpr (hk.decreasing ⟨abs_nonneg _,hd⟩
    ⟨(abs_nonneg _).trans hv,ht⟩ hv))
    (sum_nonneg fun k h => mul_nonneg (hp k h) (Pressure.loss_nonneg (hδ k h)))

theorem loss_cost (hk : RatioKernel T K) (hi : i < h)
    (ht : c ≤ T) (hd : |d| ≤ T) (hc : -d ≤ c)
    (hδ : ∀ k ∈ Ico i h, 0 ≤ δ k) (hs : d-c ≤ ∑ k ∈ Ico i h,δ k)
    (hr : ∀ k ∈ Ico i h, 0 ≤ R (k+1) ∧ R (k+1) < R k ∧ R k ≤ c)
    (hs' : ∀ k ∈ Ico i h, R k+↑(k-i:ℕ)*(R k-R (k+1)) ≤ c)
    (hz : ∀ k ∈ Ico i h, Z k = exp (-(R k-R (k+1))))
    (hb : ∀ k ∈ Ico i h, Pressure.loss (δ k)*(4*Z k/(1-Z k)^2) ≤
      B k*charge (ν k) (Z k)) :
    K c-K d ≤ ∑ k ∈ Ico i h,
      (K (R (k+1))-K (R k))*B k*charge (ν k) (Z k)*weight (Z k) (k-i) := by
  refine le_trans (loss_drop hk hi ht hd hc hδ hs hr) (sum_le_sum fun k he => ?_)
  obtain ⟨h₁,h₂,h₃⟩ := hr k he
  exact hk.portion_cost h₁ h₂ (h₃.trans ht) (hs' k he) (hz k he) (hδ k he) (hb k he)

end Layers

end
end HeatKernel.FirstFoot
