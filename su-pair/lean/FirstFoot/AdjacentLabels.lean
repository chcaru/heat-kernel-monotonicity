/-
Translate both rows of the adjacent equation, including the two additive constants.
-/
import FirstFoot.TiltRebase
import FirstFoot.AcrossSizes

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n r : ℕ} {T D : ℝ} {X : Trajectory n} {Z : Trajectory r}

theorem labels_equation (ht : 0 < T) {g : ℤ → ℝ}
    (hg : Field signedBose (Z.X T) (correction g))
    (hd : ∀ i, Z.v T i/2 = g i + D - ((X.row T ht).tilt ht (Z.X T i)).mean) (p : ℕ) :
    ∃ g' : ℤ → ℝ, Field signedBose ((Z.labels p).X T) (correction g') ∧
      ∀ i, (Z.labels p).v T i/2 = g' i + D -
        (((X.labels p).row T ht).tilt ht ((Z.labels p).X T i)).mean := by
  refine ⟨fun i => g (i+p) - p,?_,?_⟩
  · have he : correction (fun i => g (i+p)-p) = slide p (correction g) := by
      funext i; unfold correction slide; push_cast; ring
    rw [he]
    exact hg.slide p
  · intro i
    change Z.v T (i+p)/2 = g (i+p) - p + D -
      (((X.row T ht).slide p).tilt ht (Z.X T (i+p))).mean
    rw [hd,(X.row T ht).slide_mean ht p]
    ring

theorem Adjacent.labels (ha : Adjacent D X Z) (p : ℕ) :
    Adjacent D (X.labels p) (Z.labels p) := by
  intro T ht
  obtain ⟨g,hg,hd⟩ := ha T ht
  exact labels_equation ht hg hd p

end
end HeatKernel.FirstFoot
