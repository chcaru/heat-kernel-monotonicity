/-
Subtract the center and compare the sums on subsets of any fixed size.
-/
import FirstFoot.CoolEnd

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

def mean (n : ℕ) (X Y : ℤ → ℝ) := (∑ i ∈ range n, diff X Y i)/n
def dev (n : ℕ) (X Y : ℤ → ℝ) (i : ℕ) := diff X Y i - mean n X Y
def block (n : ℕ) (X Y : ℤ → ℝ) (I : Finset ℕ) := ∑ i ∈ I, dev n X Y i
def sets (n k : ℕ) := powersetCard k (range n)

variable {n k : ℕ} {X Y : ℤ → ℝ} {I : Finset ℕ}

theorem ranked (hi : I ∈ sets n k) (hm : ∀ J ∈ sets n k, block n X Y J ≤ block n X Y I)
    {i j : ℕ} (ha : i ∈ I) (hb : j ∈ range n \ I) : diff X Y j ≤ diff X Y i := by
  obtain ⟨h1,h2⟩ := mem_powersetCard.mp hi
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hb
  have hne : j ∉ I.erase i := fun h => hj' (mem_of_mem_erase h)
  have hs : insert j (I.erase i) ∈ sets n k := by
    apply mem_powersetCard.mpr
    refine ⟨insert_subset hj ((erase_subset _ _).trans h1),?_⟩
    rw [card_insert_of_notMem hne,card_erase_of_mem ha]
    have := card_pos.mpr (show I.Nonempty from ⟨i,ha⟩)
    omega
  have hh := hm _ hs
  unfold block at hh
  rw [sum_insert hne,← sum_erase_add I _ ha,add_comm] at hh
  exact (sub_le_sub_iff_right _).mp (le_of_add_le_add_left hh)

theorem cancel (g : ℕ → ℕ → ℝ) (hg : ∀ i j, g i j = -g j i) (h : I ⊆ range n) :
    ∑ i ∈ I, ∑ j ∈ range n \ I, g i j = ∑ i ∈ I, ∑ j ∈ range n, g i j := by
  have hc : ∑ i ∈ I, ∑ j ∈ I, g i j = 0 := by
    have he : ∑ i ∈ I, ∑ j ∈ I, g i j = -∑ i ∈ I, ∑ j ∈ I, g i j := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => hg j i
    linarith
  have he := sum_congr (s₁ := I) (s₂ := I) rfl fun i _ => sum_sdiff (f := g i) h
  rwa [sum_add_distrib,hc,add_zero] at he

theorem margin (X Y : ℤ → ℝ) (hn : 0 < n) (i : ℕ) :
    ∑ j ∈ range n, (diff X Y i-diff X Y j) = n*dev n X Y i := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,dev,mean,mul_sub,mul_div_cancel₀ _ hp]

end Cooling

end
end HeatKernel.FirstFoot
