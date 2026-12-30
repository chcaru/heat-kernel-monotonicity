/-
Metric pullback for a local sheet between two independent coordinate models.
-/
import PolarHeat.LocalInverseSmooth
import PolarHeat.LocalPullCriterion

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

namespace Fibre
variable (E F : Type) [TopologicalSpace E] [TopologicalSpace F]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace E X] [ChartedSpace F Y] {q : Y → X} {y : Y}

def mapIn (q : Y → X) (y : Y) := chartAt E (q y) ∘ q ∘ (chartAt F y).symm

lemma center (q : Y → X) (y : Y) :
    mapIn E F q y (chartAt F y y) = chartAt E (q y) (q y) := by
  simp only [mapIn,Function.comp_apply,(chartAt F y).left_inv (mem_chart_source F y)]

theorem sheet_lift (hq : ContinuousAt q y) :
    (chartAt E (q y)).symm ∘ mapIn E F q y =ᶠ[𝓝 (chartAt F y y)] q ∘ (chartAt F y).symm := by
  have ht : Tendsto (chartAt F y).symm (𝓝 (chartAt F y y)) (𝓝 y) := by
    have h := ((chartAt F y).symm.continuousAt
      ((chartAt F y).map_source (mem_chart_source F y))).tendsto
    rwa [(chartAt F y).left_inv (mem_chart_source F y)] at h
  filter_upwards [ht (hq ((chartAt E (q y)).open_source.mem_nhds
    (mem_chart_source E (q y))))] with w hw
  exact (chartAt E (q y)).left_inv hw

end Fibre
end
end PolarHeat.Riemann
