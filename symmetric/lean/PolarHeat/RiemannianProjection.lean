/-
The distance property follows for every Riemannian covering.
-/
import PolarHeat.RiemannianCover

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Set Metric

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y] {p : Y → X}

theorem RiemannianCover.localCover (h : RiemannianCover E F p) : LocalCover p := by
  refine LocalCover.of_local_diffeo h.2.2.1 ?_ h.1 h.2.1
  intro y v
  have a := h.2.2.2 y v v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at a
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp a

end
end PolarHeat.Riemann
