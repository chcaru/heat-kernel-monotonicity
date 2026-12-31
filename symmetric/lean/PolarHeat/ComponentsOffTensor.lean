/-
A row vanishing on a whole component has zero ordered covariant derivative there at every order.
-/
import PolarHeat.PartScalarTensor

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
theorem off_tensor {f : X → ℝ} (hs : ∀ z, f (p z) = 0) {n : ℕ}
    (v : Fin n → TangentSpace 𝓘(ℝ,E) (p y)) :
    Levi.tensor f (p y) v = 0 := by
  have ht := (chartAt E y).open_target.mem_nhds ((chartAt E y).map_source (mem_chart_source E y))
  unfold Levi.tensor
  rw [h.same_coordinates]
  apply covariant_zero
  filter_upwards [ht] with z hz
  change f ((chartAt E (p y)).symm z) = 0
  rw [← h.backward y z hz,hs]

end Part

end Components
end
end PolarHeat.Riemann
