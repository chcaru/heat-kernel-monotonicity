/-
There is no exchange of heat between distinct components. On each component, only the reciprocal volume fraction changes the kernel.
-/
import PolarHeat.AllCompactSources

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X}

namespace Part
variable (h : Part E p)
include h

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}

open scoped ENNReal

variable [CompactSpace Y] [IsRiemannianManifold 𝓘(ℝ,E) Y]
    {K : ℝ → X → X → ℝ} {L : ℝ → Y → Y → ℝ}
    (d : FundamentalSolution E μ K) (k : HeatKernel E (portion μ p) L) {s t : ℝ}
include d k

theorem inside (ht : 0 < t) (y z : Y) :
    K t (p y) (p z) = (mass μ p)⁻¹ * L t y z := by
  have he := h.identify (d.2 (p y)) k ht z
  rw [h.within,k.balance t ht z y] at he
  exact he

theorem outside (ht : 0 < t) {x : X} (hx : x ∉ Set.range p) (z : Y) :
    K t x (p z) = 0 := by
  have he := h.identify (d.2 x) k ht z
  rw [Function.extend_apply' _ _ _ hx,Pi.zero_apply,mul_zero] at he
  exact he

end Part

end Components
end
end PolarHeat.Riemann
