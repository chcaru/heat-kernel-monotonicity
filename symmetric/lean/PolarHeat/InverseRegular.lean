/-
Coordinate smoothness of each inverse branch.
-/
import PolarHeat.InverseCoordinates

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
set_option maxHeartbeats 600000 in
theorem regular : ContDiffAt ℝ ∞ (mapIn E F q y) (chartAt F y y) := by
  have h₁ : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F y).symm (chartAt F y y) :=
    contMDiffOn_chart_symm.contMDiffAt
      ((chartAt F y).open_target.mem_nhds ((chartAt F y).map_source (mem_chart_source F y)))
  have h₂ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E (q y)) (q y) :=
    contMDiffOn_chart.contMDiffAt ((chartAt E (q y)).open_source.mem_nhds (mem_chart_source E _))
  refine contMDiffAt_iff_contDiffAt.mp (ContMDiffAt.comp (f := ⇑(chartAt F y).symm)
    (g := ⇑(chartAt E (q y)) ∘ q) _ ?_ h₁)
  rw [(chartAt F y).left_inv (mem_chart_source F _)]
  exact h₂.comp _ (smooth E F c hq hi)

end Fibre
end
end PolarHeat.Riemann
