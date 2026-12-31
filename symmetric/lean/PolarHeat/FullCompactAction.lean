/-
The rescaled heat operator restricts to the component solution for every continuous initial datum, including the initial time.
-/
import PolarHeat.FullCompactSmooth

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

variable [CompactSpace X] [CompactSpace Y] [Nonempty Y] [IsRiemannianManifold 𝓘(ℝ,E) Y]
    {K : ℝ → X → X → ℝ} {L : ℝ → Y → Y → ℝ}
    (d : FundamentalSolution E μ K) (k : HeatKernel E (portion μ p) L) {s t : ℝ}
include d k

theorem operator (f : X → ℝ) (ht : 0 ≤ t) (y : Y) :
    action μ K f t (p y) = action (portion μ p) L (f ∘ p) t y := by
  rcases ht.eq_or_lt with ht|ht
  · simp [action,← ht]
  simp only [action,if_neg ht.ne',Function.comp_apply]
  have he : ∀ x ∉ Set.range p, K t (p y) x * f x = 0 := by
    intro x hx
    rw [balance d ht,h.outside d k ht hx,zero_mul]
  have hj := h.integral_local (μ:=μ) (fun x => K t (p y) x * f x) he
  simp only [h.inside d k ht,mul_assoc,integral_const_mul] at hj
  exact (mul_left_cancel₀ (inv_ne_zero (h.mass_pos d.1).ne') hj).symm

end Part

end Components
end
end PolarHeat.Riemann
