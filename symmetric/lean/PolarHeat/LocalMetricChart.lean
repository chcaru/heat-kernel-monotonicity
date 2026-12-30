/-
The smooth local inverse controls distances in an open metric ball about every point.
-/
import PolarHeat.LengthComparison

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) X]
  {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
  [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
  [IsRiemannianManifold 𝓘(ℝ,E) Y] {p : Y → X}

open Set Metric

namespace TangentIsometry

variable {E} (e : TangentIsometry E p)
include e

theorem local_metric (h : IsLocalHomeomorph p) (y : Y)
    (hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 1 (h.localInverseAt y) (h.localInverseAt y).source) :
    ∃ r > 0, ∀ a ∈ ball y r, ∀ b ∈ ball y r, dist (p a) (p b) = dist a b := by
  let f := h.localInverseAt y
  obtain ⟨d,hd,hm⟩ := Metric.mem_nhds_iff.mp
    (f.open_source.mem_nhds h.apply_self_mem_localInverseAt_source)
  let r := d/3
  have hr : 0 < r := by unfold r;positivity
  have he : ball (p y) (3*r) ⊆ f.source := by rwa [show 3*r = d by unfold r;ring]
  obtain ⟨s,hs',hu⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (f.open_target.mem_nhds h.self_mem_localInverseAt_target)
      (h.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (p y) hr)))
  exact ⟨s,hs',fun a ha b hb => e.on_chart (h.localInverseAt_symm y) hs hr he
    (hu ha).1 (hu hb).1 (hu ha).2 (hu hb).2⟩
end TangentIsometry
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

theorem inverse_smooth (y : Y) : letI := charts E h
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (h.localInverseAt y) (h.localInverseAt y).source := by
  letI := charts E h
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply of_projection E h ((h.localInverseAt y).continuousAt hx)
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [(h.localInverseAt y).open_source.mem_nhds hx] with z hz
  exact h.apply_localInverseAt_of_mem hz
end Pullback
end
end PolarHeat.Riemann
