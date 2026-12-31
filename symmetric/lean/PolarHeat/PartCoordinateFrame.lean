/-
In the induced atlas the coordinate identity carries each tangent inner product to the component.
-/
import PolarHeat.ComponentCharts
import PolarHeat.ChartInnerFormula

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

open Geometry.Tensor
variable (y : Y)

include h in
theorem same_coordinates : chartAt E (p y) (p y) = chartAt E y y :=
  (congrFun (h.forward y) y).symm

def transfer : TangentSpace 𝓘(ℝ,E) (p y) ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) y where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← Levi.center_inner,
      ← Levi.center_inner,h.same_coordinates,h.form y _ ((chartAt E y).map_source (mem_chart_source E y))]
    rfl

end Part

end Components
end
end PolarHeat.Riemann
