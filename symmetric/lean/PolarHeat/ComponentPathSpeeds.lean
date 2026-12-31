/-
Matching chart tensors imply that the inclusion of a component preserves every tangent norm.
-/
import PolarHeat.CompactJetTests
import PolarHeat.ChartInnerFormula
import PolarHeat.LiftPathLength

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X}

namespace Part
variable (h : Part E p)
include h

variable [IsManifold 𝓘(ℝ,E) ∞ X]

theorem tangent : TangentIsometry E p := by
  refine ⟨h.smooth,?_⟩
  intro y v
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E (p y)) (p y) :=
    contMDiffOn_chart.contMDiffAt ((chartAt E (p y)).open_source.mem_nhds (mem_chart_source E _))
  have hg := mfderiv_comp y (hc.mdifferentiableAt (by simp))
    ((h.smooth y).mdifferentiableAt (by simp))
  rw [← h.forward,chart_differential,chart_differential] at hg
  have hd : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p y v : E) = (v : E) := (DFunLike.congr_fun hg v).symm
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← Levi.center_inner,
    ← Levi.center_inner,h.form y _ ((chartAt E y).map_source (mem_chart_source E y))]
  have hu : chartAt E y y = chartAt E (p y) (p y) := congrFun (h.forward y) y
  rw [hu,hd]

end Part

end Components
end
end PolarHeat.Riemann
