/-
Every joined metric cover carries a smooth Riemannian structure inducing its original distance, with smooth projection and lifts.
-/
import PolarHeat.PulledDistance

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

theorem smooth_model (c : LocalCover p) (j : PolarHeat.Joined Y) :
    ∃ (_ : ChartedSpace E Y) (_ : IsManifold 𝓘(ℝ,E) ∞ Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)),
      IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y) ∧
      IsRiemannianManifold 𝓘(ℝ,E) Y ∧ SmoothCover E p := by
  let h := c.2.1.isLocalHomeomorph
  letI := Pullback.charts E h
  letI := Pullback.manifold E h
  letI := Pullback.tensor E h
  refine ⟨Pullback.charts E h,Pullback.manifold E h,Pullback.tensor E h,
    Pullback.smooth_tensor E h,⟨fun a b => ?_⟩,c,
    ⟨Pullback.smooth E h,Pullback.preserves E h⟩,fun u v => Pullback.of_projection E h u v⟩
  exact congrArg (fun n : MetricSpace Y => @edist Y n.toEDist a b) (c.pulled E j).symm

end LocalCover

end
end PolarHeat.Riemann
