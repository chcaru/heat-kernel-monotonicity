/-
Across a maximizing subset every force difference has the required sign.
-/
import FirstFoot.CoolSubset

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {n k : ℕ} {T : ℝ} {X Y F G : ℤ → ℝ} {I : Finset ℕ}

def edge (T : ℝ) (X Y : ℤ → ℝ) (i j : ℕ) :=
  wrapped T force (X j-X i)-wrapped T force (Y j-Y i)

theorem edge_neg (i j : ℕ) : edge T X Y i j = -edge T X Y j i := by
  unfold edge
  rw [← neg_sub (X i),← neg_sub (Y i),wrapped_neg forceInteraction,
    wrapped_neg forceInteraction]
  ring

theorem cross (hn : 0 < n) (X Y : ℤ → ℝ) (hi : I ⊆ range n) :
    ∑ i ∈ I, ∑ j ∈ range n \ I, (diff X Y i-diff X Y j) = n*block n X Y I := by
  rw [cancel (fun i j : ℕ => diff X Y i-diff X Y j) (fun _ _ => (neg_sub _ _).symm) hi,
    block,mul_sum]
  exact sum_congr rfl fun i _ => margin X Y hn i

theorem edge_sum (h : Row n T X F) (l : Row n T Y G) (hi : I ⊆ range n) :
    ∑ i ∈ I, ∑ j ∈ range n \ I, edge T X Y i j = block n F G I := by
  rw [cancel (edge T X Y) edge_neg hi,block]
  have hz : mean n F G = 0 := by
    simp only [mean,diff,sum_sub_distrib,h.total,l.total,sub_self,zero_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [edge,sum_sub_distrib,h.arranged,l.arranged,dev,hz,sub_zero,diff]

theorem nonneg (hn : 0 < n) (hi : I ∈ sets n k)
    (hm : ∀ J ∈ sets n k, block n X Y J ≤ block n X Y I) :
    0 ≤ block n X Y I := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  apply nonneg_of_mul_nonneg_right _ hp
  rw [← cross hn X Y (mem_powersetCard.mp hi).1]
  exact sum_nonneg fun _ ha => sum_nonneg fun _ hb => sub_nonneg.mpr (ranked hi hm ha hb)

theorem block_accel (h : Row n T X F) (l : Row n T Y G) (hi : I ∈ sets n k)
    (hm : ∀ J ∈ sets n k, block n X Y J ≤ block n X Y I) :
    rate n T * block n X Y I ≤ block n F G I := by
  have hs := (mem_powersetCard.mp hi).1
  rw [rate,mul_assoc,← cross h.pos X Y hs,← edge_sum h l hs,mul_sum]
  refine sum_le_sum fun i ha => ?_
  rw [mul_sum]
  exact sum_le_sum fun _ hb => force_gap h l (hs ha) (mem_sdiff.mp hb).1 (ranked hi hm ha hb)

end Cooling

end
end HeatKernel.FirstFoot
