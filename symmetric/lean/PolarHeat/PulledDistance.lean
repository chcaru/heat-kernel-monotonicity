/-
The pullback distance agrees globally with any joined covering metric giving the same local isometries.
-/
import PolarHeat.RiemannianOver
import PolarHeat.SmoothCover

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {Y : Type} [m : MetricSpace Y] [PreconnectedSpace Y] {p : Y → X}

namespace LocalCover
include E

theorem pulled (c : LocalCover p) (j : PolarHeat.Joined Y) :
    Pullback.distance E c.2.1.isLocalHomeomorph = m := by
  let h := c.2.1.isLocalHomeomorph
  let n := Pullback.distance E h
  letI := Pullback.charts E h
  letI := Pullback.tensor E h
  have g := @SmoothCover.metric E _ _ X _ _ _ Y n _ _ p (Pullback.smooth_cover E h c.2.1 c.1)
  have hi := @intrinsic_over Y n E _ _ _ _ (Pullback.intrinsic E h) Y m X _ p p g c j (Homeomorph.refl Y) rfl
  apply MetricSpace.ext
  apply Dist.ext
  exact funext fun x => funext fun y => (@Isometry.dist_eq Y Y n.toPseudoMetricSpace m.toPseudoMetricSpace _ hi x y).symm

end LocalCover

end
end PolarHeat.Riemann
