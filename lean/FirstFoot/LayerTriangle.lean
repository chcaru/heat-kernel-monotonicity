/-
The two summation orders of the triangle of pairs and layers.
-/
import FirstFoot.LayerTotal
import FirstFoot.BlockPrice

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace Layers

open BlockCost

variable {n h i j : ℕ} {A b : ℕ → ℝ}

theorem triangle (h : ℕ) (C : ℕ → ℕ → ℝ) :
    ∑ i ∈ range h, ∑ k ∈ Ico i h, C i k =
    ∑ k ∈ range h, ∑ i ∈ range (k+1), C i k := by
  let F := fun i k => if i ≤ k then C i k else 0
  have he (i : ℕ) : (∑ k ∈ Ico i h, C i k) = ∑ k ∈ range h, F i k := by
    have hu : Ico i h = (range h).filter (fun k => i ≤ k) := by
      ext k; simp [and_comm]
    rw [hu,sum_filter]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hu : range (k+1) = (range h).filter (fun i => i ≤ k) := by
    ext i; rw [mem_filter,mem_range,mem_range]
    rw [mem_range] at hk
    omega
  rw [hu,sum_filter]

theorem charge_sum (k : ℕ) (b : ℕ → ℝ) (z : ℝ) :
    ∑ i ∈ range (k+1), b i*weight z (k-i) =
    ∑ i ∈ range (k+1), b (k-i)*weight z i := by
  rw [← sum_range_reflect (fun i => b i*weight z (k-i))]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [Nat.add_sub_cancel,show k-(k-i)=i by omega]

theorem redistribute {Z P : ℕ → ℝ}
    (hc : ∀ k, k < h → 0 ≤ budget n A b k)
    (hs : ∀ k, k < h →
      P k * (∑ i ∈ range (k+1), b (k-i)*weight (Z k) i) ≤ 1)
    (hp : ∀ i, i < h → pair n A b i ≤
      ∑ k ∈ Ico i h,budget n A b k*P k*weight (Z k) (k-i)*b i) :
    (∑ i ∈ range h, pair n A b i) ≤ ∑ k ∈ range h, budget n A b k := by
  apply le_trans (sum_le_sum (fun i h => hp i (mem_range.mp h)))
  rw [triangle h (fun i k => budget n A b k*P k*weight (Z k) (k-i)*b i)]
  refine sum_le_sum fun k hk => ?_
  rw [mem_range] at hk
  have hi := mul_le_mul_of_nonneg_left (hs k hk) (hc k hk)
  rw [mul_one,← charge_sum,mul_sum,mul_sum] at hi
  apply le_trans _ hi
  apply sum_le_sum
  intro i _
  exact le_of_eq (by ring)

end Layers

end
end HeatKernel.FirstFoot
