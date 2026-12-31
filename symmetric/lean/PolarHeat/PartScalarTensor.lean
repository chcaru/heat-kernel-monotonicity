/-
Compare all ordered components of a scalar covariant derivative on a clopen component with those on the ambient manifold.
-/
import PolarHeat.PartCoordinateFrame
import PolarHeat.ScalarTensor
import PolarHeat.LocalCovariantScale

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

theorem scalar_tensor {f : X → ℝ} {u : Y → ℝ} {c : ℝ} {n : ℕ}
    (hs : ∀ z, f (p z) = c * u z) (v : Fin n → TangentSpace 𝓘(ℝ,E) (p y)) :
    Levi.tensor f (p y) v = c * Levi.tensor u y (h.transfer y ∘ v) := by
  have ht := (chartAt E y).open_target.mem_nhds ((chartAt E y).map_source (mem_chart_source E y))
  have he : inChart E f (p y) =ᶠ[𝓝 (chartAt E y y)] c • inChart E u y := by
    filter_upwards [ht] with z hz
    change f ((chartAt E (p y)).symm z) = c * u ((chartAt E y).symm z)
    rw [← h.backward y z hz,hs]
  have hg : chartForm (p y) =ᶠ[𝓝 (chartAt E y y)] chartForm y := by
    filter_upwards [ht] with z hz using (h.form y z hz).symm
  unfold Levi.tensor
  rw [h.same_coordinates]
  exact covariant_germ _ hg he

end Part

end Components
end
end PolarHeat.Riemann
