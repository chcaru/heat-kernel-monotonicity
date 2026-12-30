/-
The metric pullback for a local inverse of a Riemannian covering.
-/
import PolarHeat.InverseRegular

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {x : X} {a : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Metric
namespace Fibre

variable {y : Y} {b : F} {p : X → Y} {q : Y → X}

variable (E F) (c : LocalCover p) (hq : ContinuousAt q y) (hi : p ∘ q =ᶠ[𝓝 y] id)
include c hq hi

set_option maxHeartbeats 650000 in
theorem sheet_metric :
    Pull (chartForm y) (chartForm (q y)) (mapIn E F q y) (chartAt F y y) := by
  have ht : Tendsto (chartAt F y).symm (𝓝 (chartAt F y y)) (𝓝 y) := by
    have h := ((chartAt F y).symm.continuousAt
      ((chartAt F y).map_source (mem_chart_source F y))).tendsto
    rwa [(chartAt F y).left_inv (mem_chart_source F y)] at h
  obtain ⟨r,hr,hd⟩ := c.2.2 (q y)
  have hh := (sheet_lift E F hq).and
    ((ht.eventually hi).and (ht.eventually (hq (ball_mem_nhds _ hr))))
  refine pull ?_ ((chartAt F y).map_source (mem_chart_source F _))
    (c.local_data E F (q y)).2 ((regular E F c hq hi).of_le (by decide)) ?_
  · rw [center]
    exact (chartAt E (q y)).map_source (mem_chart_source E _)
  filter_upwards [hh,hh.eventually_nhds] with u h hu
  filter_upwards [hu] with z hz
  have h₁ := h.1
  have h₂ := hz.1
  have h₃ := h.2.1
  have h₄ := hz.2.1
  simp only [Function.comp_apply,id_eq] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,←hd _ h.2.2 _ hz.2.2,h₃,h₄]

end Fibre
end
end PolarHeat.Riemann
