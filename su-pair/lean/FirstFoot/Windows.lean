/-
A regrouping lemma for an absolutely convergent series on the integers.
The two ends may have different truncation lengths.
-/
import FirstFoot.ForceTail
import Mathlib.Order.Filter.AtTopBot.Finset

open Finset Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

private def window (l k : ℕ) : Finset ℤ :=
  Finset.Ico (-(l:ℤ)) 0 ∪ (range k).image (fun i : ℕ => (i:ℤ))

private theorem window_tendsto {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Tendsto (fun m : ℕ => window m (k + m*n)) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro a b hab
    unfold window
    refine union_subset_union (Finset.Ico_subset_Ico (by omega) le_rfl) ?_
    exact image_subset_image (range_mono (Nat.add_le_add_left (Nat.mul_le_mul_right n hab) k))
  · intro z
    refine ⟨z.natAbs+1, ?_⟩
    rcases lt_or_ge z 0 with h | h
    · exact mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, h⟩)
    · have := Nat.le_mul_of_pos_right (z.natAbs+1) hn
      exact mem_union_right _ (mem_image.mpr ⟨z.toNat, mem_range.mpr (by omega), by omega⟩)

private theorem window_sum (l k : ℕ) (f : ℤ → ℝ) :
    ∑ i ∈ window l k, f i = ∑ i ∈ Finset.Ico (-(l:ℤ)) 0, f i + ∑ i ∈ range k, f i := by
  have hd : Disjoint (Finset.Ico (-(l:ℤ)) 0) ((range k).image (fun i : ℕ => (i:ℤ))) := by
    refine disjoint_left.mpr fun i hi he => ?_
    obtain ⟨j, _, hj⟩ := mem_image.mp he
    have := (Finset.mem_Ico.mp hi).2
    omega
  rw [window, sum_union hd, sum_image (by exact_mod_cast Nat.cast_injective.injOn)]

theorem period_sum (f : ℕ → ℝ) (m n : ℕ) :
    ∑ i ∈ range (m*n), f i = ∑ j ∈ range m, ∑ i ∈ range n, f (j*n+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- A lower bound obtained by dropping the entire left tail and
bounding the right tail uniformly on finite unions of periods. -/
theorem series_lower {f : ℤ → ℝ} {F B : ℝ} {n : ℕ} (hn : 0 < n) (k : ℕ)
    (hf : HasSum f F) (hl : ∀ i, i < 0 → 0 ≤ f i)
    (hr : ∀ m : ℕ, B ≤ ∑ j ∈ range m, ∑ i ∈ range n, f (↑(k+i) + ↑j*(n:ℤ))) :
    ∑ i ∈ range k, f i + B ≤ F := by
  have ht : Tendsto (fun m : ℕ => ∑ i ∈ window m (k + m*n), f i) atTop (𝓝 F) :=
    (show Tendsto (fun s : Finset ℤ => ∑ i ∈ s, f i) atTop (𝓝 F) from hf).comp
      (window_tendsto hn k)
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun m => ?_
  rw [window_sum, sum_range_add, period_sum]
  refine le_add_of_nonneg_of_le (sum_nonneg fun i hi => hl i (Finset.mem_Ico.mp hi).2)
    (add_le_add le_rfl ((hr m).trans ?_))
  apply le_of_eq
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

end
end HeatKernel.FirstFoot
