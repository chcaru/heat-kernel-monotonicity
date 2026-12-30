/-
The projection preserves every tangent norm under the pullback tensor.
-/
import PolarHeat.LiftMetricTensor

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

abbrev tensor : letI := charts E h
    RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y) := by
  letI := charts E h
  haveI := manifold E h
  exact ⟨(liftedMetric E h).toRiemannianMetric⟩

theorem smooth_tensor : letI := charts E h
    haveI := manifold E h
    letI := tensor E h
    IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y) := by
  letI := charts E h
  haveI := manifold E h
  letI := tensor E h
  exact ⟨(liftedMetric E h).inner,(liftedMetric E h).contMDiff,fun _ _ _ => rfl⟩

theorem continuous_tensor : letI := charts E h
    haveI := manifold E h
    letI := tensor E h
    IsContinuousRiemannianBundle E (fun y : Y => TangentSpace 𝓘(ℝ,E) y) := by
  letI := charts E h
  haveI := manifold E h
  letI := tensor E h
  exact ⟨(liftedMetric E h).inner,(liftedMetric E h).contMDiff.continuous,fun _ _ _ => rfl⟩

theorem preserves (y : Y) : letI := charts E h
    letI := tensor E h
    ∀ v : TangentSpace 𝓘(ℝ,E) y, ‖mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p y v‖ = ‖v‖ := by
  letI := charts E h
  letI := tensor E h
  intro v
  rw [differential E h y v]
  rfl
end Pullback
end
end PolarHeat.Riemann
