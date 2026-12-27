/-
Include the two end terms of the summation by parts.
-/
import FirstFoot.LayerSums

open Finset

namespace HeatKernel.FirstFoot
noncomputable section

namespace Layers

variable {n h i j : ℕ} {A b : ℕ → ℝ}

theorem whole (hn : 4 ≤ n) (b : ℕ → ℝ) :
    ∑ k ∈ range n, b k = mass n b 0 + b (n-1) := by
  rw [mass, ← range_eq_Ico, show mirror n 0+1 = n-1 by unfold mirror; omega]
  rw [← sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]

theorem initial (hn : 4 ≤ n) (hb : BlockSigns n b) (ha : A (n-1) ≤ A (mirror n 0)) :
    margin n A b 0 ≤ ∑ k ∈ range n, A k * b k := by
  have h₀ : 0 ≤ mass n b 0 :=
    hb.upper _ _ (by unfold mirror;omega) (by omega)
  have ht := hb.total
  rw [whole hn] at ht
  rw [whole hn,margin]
  linarith only [mul_le_mul_of_nonneg_right ha h₀,congrArg (fun t => A (n-1)*t) ht]

theorem enough (hn : 4 ≤ n) (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (hb : BlockSigns n b)
    (ha : A (n-1) ≤ A (mirror n 0))
    (ht : A (mirror n h) ≤ A h) (hc : 0 ≤ b h)
    (hu : (∑ i ∈ range h, pair n A b i) ≤ ∑ i ∈ range h, budget n A b i) :
    0 ≤ ∑ k ∈ range n, A k*b k := by
  have hv : 0 ≤ margin n A b h := by
    rw [terminal hh]
    exact mul_nonneg (sub_nonneg.mpr ht) hc
  apply le_trans _ (initial hn hb ha)
  linarith only [hv,hu,telescope hh A b]

end Layers

end
end HeatKernel.FirstFoot
