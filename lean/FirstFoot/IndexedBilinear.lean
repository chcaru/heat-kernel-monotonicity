/-
The common indexed theorem with coefficient data around the selected exponent.
-/
import FirstFoot.IndexedCover
import FirstFoot.IndexedContour
import FirstFoot.AdjacentLabels

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {p m : ℕ} (M : Motion (m+1) (p+1)) (Y : Trajectory m)
    (W : Trajectory (m+1)) {T : ℝ} (hy : Y.flatEnd) (hw : W.flatEnd) (ht : 0 < T)
variable (Z : Trajectory (m+2))

include hy hw in
theorem indexed_bilinear {g : ℤ → ℝ}
    (hz : Adjacent M.turn.val M.trajectory Z)
    (hg : Field signedBose (M.X T) (correction g))
    (hd : ∀ i, M.v T i/2 = g i + M.turn.val - ((Y.row T ht).tilt ht (M.X T i)).mean)
    {b : ℝ} (A : Laurent.Deformation (M.P ht)) (hb : 0 < b)
    (ha : M.AdjacentMinor (Y.labels p) (Z.labels p) ht A.B b) :
    ∃ q : IntegerLaw, (∀ j, HasDerivAt (M.steinAt (Y.labels p) ht A j) (-q.cdf j) 0) ∧
      q.Full ∧ q.mean < 1 := by
  obtain ⟨g',hg',hd'⟩ := labels_equation (Z := M.trajectory) (X := Y) ht hg hd p
  have hz' := hz.labels p
  rw [← M.chart_eq] at hg' hd' hz'
  exact M.indexed_contour (Y.labels p) (Z.labels p) ht (M.lower_fold_labels Y hy ht)
    (M.indexed_cover Y W hy hw ht) hz' hg' hd' A hb ha (by omega)

end Motion

end
end HeatKernel.FirstFoot
