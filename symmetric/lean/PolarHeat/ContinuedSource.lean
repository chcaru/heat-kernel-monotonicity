/-
Continue the point-source solution by zero off its component and divide by the mass of that component.
-/
import PolarHeat.ZeroFlowContinuity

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

variable [CompactSpace Y] {o : Y} {u : ℝ → Y → ℝ}
    (d : DeltaSolution E (portion μ p) o u)

include d

theorem continue_source :
    DeltaSolution E μ (p o) (fun t x => (mass μ p)⁻¹ * Function.extend p (u t) 0 x) where
  continuous := continuousOn_const.mul (h.continued d.continuous)
  twice t ht x := contDiffAt_const.mul (h.twice_zero (d.twice _ ht) x)
  equation t ht x := by
    rw [laplacian_smul (h.twice_zero (d.twice _ ht)),h.laplace_zero]
    apply HasDerivAt.const_mul
    by_cases hx : x ∈ Set.range p
    · obtain ⟨y,rfl⟩ := hx
      simp_rw [h.within]
      exact d.equation t ht y
    simp only [Function.extend_apply' _ _ x hx,Pi.zero_apply]
    exact hasDerivAt_const _ _
  initial f hf := by
    refine (d.initial (f ∘ p) (hf.comp h.smooth)).congr' ?_
    filter_upwards with t
    have he := h.integral_pair μ f (u t)
    symm
    simp_rw [mul_assoc,integral_const_mul]
    simpa only [Function.comp_apply,mul_comm (f _)] using he.symm

end Part

end Components
end
end PolarHeat.Riemann
