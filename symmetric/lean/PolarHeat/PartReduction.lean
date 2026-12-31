/-
Testing a solution on the whole manifold against a function supported on a component.
-/
import PolarHeat.ZeroContinuation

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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}

open scoped ENNReal

theorem integral_local (f : X → ℝ) (hf : ∀ x ∉ Set.range p, f x = 0) :
    ∫ y, f (p y) ∂portion μ p = (mass μ p)⁻¹ * ∫ x, f x ∂μ := by
  rw [h.exchange, setIntegral_eq_integral_of_forall_compl_eq_zero hf]

theorem integral_pair (μ : Measure X) (f : X → ℝ) (g : Y → ℝ) :
    ∫ y, f (p y) * g y ∂portion μ p =
      (mass μ p)⁻¹ * ∫ x, f x * Function.extend p g 0 x ∂μ := by
  have hv : ∀ x ∉ Set.range p, f x * Function.extend p g 0 x = 0 := by
    intro x hx
    rw [Function.extend_apply' _ _ _ hx,Pi.zero_apply,mul_zero]
  rw [← h.integral_local (fun x => f x * Function.extend p g 0 x) hv]
  simp only [h.within]

end Part

end Components
end
end PolarHeat.Riemann
