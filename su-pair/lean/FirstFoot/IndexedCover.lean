/-
The flat rows furnish the two comparison hypotheses in the moving chart.
-/
import FirstFoot.LowerCover
import FirstFoot.PhaseSigns

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {p m : ℕ} (M : Motion (m+1) (p+1)) (Y : Trajectory m)
    (W : Trajectory (m+1)) {T : ℝ} (hy : Y.flatEnd) (hw : W.flatEnd) (ht : 0 < T)

include M hy ht in
theorem lower_fold_labels : Folded m ((Y.labels p).X T) 1 := by
  have hi := M.turn.index
  exact Folded.slide (Y.flat_folds (a := 1+2*(p:ℤ)) (by omega) (by omega) hy ht)

include hy hw ht in
theorem indexed_cover (i : ℤ) : pairCenter ((Y.labels p).X T) (-1) i < M.first T := by
  change pairCenter (slide p (Y.X T)) (-1) i < _
  rw [slide_center,M.original_center,show (-1:ℤ)+2*p = 2*↑(p+1:ℕ)-3 by omega]
  exact M.lower_cover Y W hy hw ht (i+p)

end Motion

end
end HeatKernel.FirstFoot
