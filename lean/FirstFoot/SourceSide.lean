/-
The two sides of a target and the force of an unmatched source.
-/
import FirstFoot.TwinSeries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Interlace

variable {T x y h k : ℝ}

theorem left_source (hh : 0 ≤ h) (hk : h ≤ k) (hx : k < x) (ht : x ≤ T) :
    duo T x k ≤ duo T x h := by
  have he := right_source (sub_nonneg.mpr ht) (sub_lt_sub_left hx T)
    (sub_le_sub_left hk T) (sub_le_self T hh)
  rwa [reverse,reverse,neg_le_neg_iff] at he

theorem left_neg (hh : 0 ≤ h) (hx : h < x) (ht : x < T) : duo T x h < 0 := by
  have hu := left_source le_rfl hh hx ht.le
  apply hu.trans_lt
  have hp := pos (hh.trans_lt hx) ht
  rw [duo,zero_sub,zero_add,odd]
  linarith only [hp]

theorem right_lower (hx : 0 ≤ x) (hh : x < h) (ht : h ≤ T) :
    2*wf T (T-x) ≤ duo T x h := by
  rw [← at_end]
  exact right_source hx hh ht le_rfl

theorem right_pos (hx : 0 < x) (hh : x < h) (ht : h ≤ T) :
    0 < duo T x h :=
  lt_of_lt_of_le (mul_pos (by norm_num) (pos (sub_pos.mpr (hh.trans_le ht))
    (sub_lt_self T hx))) (right_lower hx.le hh ht)

theorem target (hx : 0 < x) (hxy : x ≤ y) (hy : y < T)
    (hh : 0 ≤ h) (ht : h ≤ T) (hs : h < x ∨ y < h) :
    duo T x h ≤ duo T y h := by
  apply sub_le_sub
  · rcases hs with hl|hr
    · rw [← neg_sub x h,← neg_sub y h,odd,odd,neg_le_neg_iff]
      exact anti (by linarith) (by linarith) (by linarith)
    · exact anti (by linarith) (by linarith) (by linarith)
  · exact anti (by linarith) (by linarith) (by linarith)

end Interlace

end
end HeatKernel.FirstFoot
