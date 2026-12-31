/-
The reciprocal component mass contributes an additive spatial constant to the logarithm. Even at a cut point the derivative limit is unchanged.
-/
import PolarHeat.ComponentDistance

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

variable [CompactSpace X] [CompactSpace Y] [IsRiemannianManifold 𝓘(ℝ,E) Y]
    {K : ℝ → X → X → ℝ} {L : ℝ → Y → Y → ℝ}
    (d : FundamentalSolution E μ K) (k : HeatKernel E (portion μ p) L)
include d k

open Function Set

theorem log_limit (a : Y) {c : ℝ → X} {B : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0)
    (hr : riemannianEDist 𝓘(ℝ,E) (p a) (c 0) < ⊤)
    (hb : HasDerivAt (fun u => (riemannianEDist 𝓘(ℝ,E) (p a) (c u)).toReal^2/2) B 0) :
    Tendsto (fun t : ℝ => 2*t*deriv (fun u => Real.log (K t (p a) (c u))) 0)
      (𝓝[>] 0) (𝓝 (-B)) := by
  letI : Nonempty Y := ⟨a⟩
  have hx := h.remains (mem_range_self a) hr
  let j := invFun p ∘ c
  have hj : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) j 0 :=
    ((h.back hx).mdifferentiableAt (by simp)).comp 0 hc
  have he : (p ∘ j) =ᶠ[𝓝 (0:ℝ)] c := by
    filter_upwards [hc.continuousAt.eventually (h.embedding.isOpen_range.mem_nhds hx)]
      with u hu using invFun_eq hu
  have hd : HasDerivAt (fun u => dist a (j u)^2/2) B 0 := by
    apply hb.congr_of_eventuallyEq
    filter_upwards [he] with u hu
    rw [← h.finite,show p (j u) = c u from hu]
  apply (k.logarithmic_limit hj hd).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hL : (fun u => Real.log (K t (p a) (c u))) =ᶠ[𝓝 (0:ℝ)]
      fun u => Real.log (mass μ p)⁻¹ + Real.log (L t a (j u)) := by
    filter_upwards [he] with u hu
    rw [← show p (j u) = c u from hu,h.inside d k ht,
      Real.log_mul (inv_ne_zero (h.mass_pos d.1).ne') (k.positive ht _ _).ne']
  rw [hL.deriv_eq,deriv_const_add]

end Part

end Components
end
end PolarHeat.Riemann
