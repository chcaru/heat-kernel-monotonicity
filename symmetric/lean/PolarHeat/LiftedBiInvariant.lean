/-
Transferring the bi-invariant distance to translations in the cover.
-/
import PolarHeat.SmoothGroupOperations
import PolarHeat.LiftedIsometry

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] [Group X]
    {p : Y → X}

lemma LocalCover.bi [Group Y] [IsTopologicalGroup Y] [CompactSpace Y]
    {F : Y →* X} (c : LocalCover F) (hy : PolarHeat.Joined Y)
    (l : ∀ x : X, Isometry (fun z => x * z)) (r : ∀ x : X, Isometry (fun z => z * x)) :
    (∀ y : Y, Isometry (fun z => y * z)) ∧ ∀ y : Y, Isometry (fun z => z * y) := by
  constructor
  · intro y
    apply c.isometry hy (Homeomorph.mulLeft y)
    intro a b
    simpa using (l (F y)).dist_eq (F a) (F b)
  intro y
  apply c.isometry hy (Homeomorph.mulRight y)
  intro a b
  simpa using (r (F y)).dist_eq (F a) (F b)

end
end PolarHeat.Riemann
