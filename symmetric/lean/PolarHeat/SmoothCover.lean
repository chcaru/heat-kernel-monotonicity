/-
A topological covering of a Riemannian manifold carries an intrinsic local isometry.
-/
import PolarHeat.LocalMetricChart

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
  {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
  [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
  {p : Y → X}

open Set Metric

/-- A Riemannian covering with the differential comparison and the
local smooth lifting property for maps from manifolds. -/
structure SmoothCover (p : Y → X) : Prop where
  metric : LocalCover p
  tangent : TangentIsometry E p
  lift : ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace D Z] {z : Z} {f : Z → Y},
    ContinuousAt f z → ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (p ∘ f) z →
    ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f z

end
end PolarHeat.Riemann

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

namespace Pullback

variable {Y : Type} [TopologicalSpace Y] {p : Y → X} (h : IsLocalHomeomorph p)
open Set

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [g : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [gs : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X] [T3Space Y] [PreconnectedSpace Y]

abbrev distance : MetricSpace Y := by
  letI := charts E h
  haveI := manifold E h
  letI := tensor E h
  haveI := continuous_tensor E h
  exact pathMetric E Y

omit [IsRiemannianManifold 𝓘(ℝ,E) X] in
theorem intrinsic : letI := charts E h
    letI := tensor E h
    letI := distance E h
    IsRiemannianManifold 𝓘(ℝ,E) Y := by
  letI := charts E h
  haveI := manifold E h
  letI := tensor E h
  haveI := continuous_tensor E h
  exact pathMetric_agrees E Y

theorem smooth_cover (hp : IsCoveringMap p) (ho : Function.Surjective p) :
    letI := charts E h
    letI := tensor E h
    letI := distance E h
    SmoothCover E p := by
  letI := charts E h
  letI := tensor E h
  letI := distance E h
  haveI := intrinsic E h
  have em : TangentIsometry E p := ⟨smooth E h,preserves E h⟩
  exact ⟨⟨ho,hp,fun y => em.local_metric h y ((inverse_smooth E h y).of_le (by simp))⟩,
    em,fun h₁ h₂ => of_projection E h h₁ h₂⟩
end Pullback
end
end PolarHeat.Riemann
