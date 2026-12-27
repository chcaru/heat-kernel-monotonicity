/-
Compare two moving pairs when the target displacement dominates the source displacement.
-/
import FirstFoot.SourceSide

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Interlace

variable {T x y h k : ℝ}

theorem matched (hx : 0 < x) (hxy : x ≤ y) (hy : y < T)
    (hh : 0 < h) (hT : h ≤ T) (hk : 0 < k) (kt : k ≤ T)
    (hs : h < x ∧ k < y ∨ x < h ∧ y < k ∨ h = x ∧ k = y)
    (hd : k-h ≤ y-x) :
    duo T x h ≤ duo T y k := by
  rcases le_total h k with hu|hu
  · apply sub_le_sub
    · rcases hs with ⟨hl,_⟩ | ⟨_,hr⟩ | ⟨rfl,rfl⟩
      · rw [← neg_sub x h,← neg_sub y k,odd,odd,neg_le_neg_iff]
        exact anti (by linarith) (by linarith) (by linarith)
      · exact anti (by linarith) (by linarith) (by linarith)
      · simp
    · exact anti (by linarith) (by linarith) (by linarith)
  rcases hs with ⟨hl,_⟩ | ⟨_,hr⟩ | ⟨rfl,rfl⟩
  · exact (target hx hxy hy hh.le hT (Or.inl hl)).trans
      (left_source hk.le hu (hl.trans_le hxy) hy.le)
  · exact (target hx hxy hy hh.le hT (Or.inr (hr.trans_le hu))).trans
      (right_source (hx.le.trans hxy) hr hu hT)
  · rw [le_antisymm hxy hu]

theorem single (hx : 0 < x) (hxy : x ≤ y) (hy : y < T) :
    wf T (T-x) ≤ wf T (T-y) := anti (by linarith) (by linarith) (by linarith)

end Interlace

end
end HeatKernel.FirstFoot
