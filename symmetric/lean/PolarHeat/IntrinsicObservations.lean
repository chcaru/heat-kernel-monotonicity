/-
The squared distance to every nearby anchor is smooth at the base point.
-/
import PolarHeat.IsometrySmooth

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

theorem observe (y : Y) : ∀ᶠ a in 𝓝 y, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,ℝ) ∞
    (fun z => dist z a ^ 2 / 2) y := by
  filter_upwards [obs_smooth (E:=F) y] with a ha
  have hy := mem_chart_source F y
  have hb := (chartAt F y).open_source.mem_nhds hy
  have hc : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F y) y :=
    contMDiffOn_chart.contMDiffAt hb
  apply ((contMDiffAt_iff_contDiffAt.mpr ha).comp y hc).congr_of_eventuallyEq
  filter_upwards [hb] with z hz
  rw [Function.comp_apply,obs,(chartAt F y).left_inv hz]
end ProductMetric

end
end PolarHeat.Riemann
