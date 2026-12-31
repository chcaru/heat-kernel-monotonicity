/-
Transfer the Hilbert norm of each iterated derivative, including order zero, with its positive normalization factor.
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

open Real

theorem scalar_bound {f : X → ℝ} {u : Y → ℝ} {c : ℝ} (hc : 0 < c)
    (hs : ∀ z, f (p z) = c * u z) (n : ℕ)
    {ι : Type} [Fintype ι] (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,E) (p y))) :
    sqrt (∑ v : Fin n → ι, Levi.tensor f (p y) (a ∘ v)^2) =
      c * sqrt (∑ v : Fin n → ι, Levi.tensor u y ((a.map (h.transfer y)) ∘ v)^2) := by
  have H : ⇑(a.map (h.transfer y)) = h.transfer y ∘ a :=
    funext (OrthonormalBasis.map_apply a _)
  simp_rw [H,h.scalar_tensor y hs,mul_pow]
  rw [← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le]
  rfl

end Part

end Components
end
end PolarHeat.Riemann
