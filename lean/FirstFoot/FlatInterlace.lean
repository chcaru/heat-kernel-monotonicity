/-
Strict interlacing of all consecutive sizes, including the cases with one or two sites.
-/
import FirstFoot.HalfInterlace

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Interlace

variable {n i : ℕ} {T : ℝ} (A : Trajectory n) (B : Trajectory (n+1))
    (ha : A.flatEnd) (hb : B.flatEnd)
include ha hb

theorem preceding (hi : i < n) (ht : 0 < T) :
    B.X T i < A.X T i := by
  by_cases h : i < n/2
  · exact first A B ha hb h ht
  by_cases h' : 2*i ≤ n
  · exact center A B ha hb hi (by omega) h' ht
  have he := second_match A B ha hb (i := n-1-i) (by omega) ht
  rw [(sym A ha ht).reflected i hi,
    show n-1-i+1=n+1-1-i by omega,(sym B hb ht).reflected i (by omega)] at he
  linarith only [he]

theorem interlace (hi : i < n) (ht : 0 < T) :
    B.X T i < A.X T i ∧ A.X T i < B.X T (↑(i+1:ℕ)) := by
  refine ⟨preceding A B ha hb hi ht,?_⟩
  have he := preceding A B ha hb (i := n-1-i) (by omega) ht
  rw [(sym A ha ht).reflected i hi,
    show n-1-i=n+1-1-(i+1) by omega,(sym B hb ht).reflected (i+1) (by omega)] at he
  linarith only [he]

end Interlace

end
end HeatKernel.FirstFoot
