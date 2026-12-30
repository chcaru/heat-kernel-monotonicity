/-
Section 9. The directional logarithmic-gradient limit holds all the way to the cut locus.
-/
import PolarHeat.IntegratedGradient
import PolarHeat.CompactPositivity

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open scoped ENNReal

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t s : ℝ}
namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

variable {c : ℝ → X} (hc : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0)
include hc

open Gradient Real
variable {a y : X} {r C R ε B A : ℝ}

/-- The endpoint derivative only needs differentiability of the energy along the given curve.
This includes cut points where the distance is not differentiable in all directions. -/
theorem logarithmic_limit (hb : HasDerivAt (fun u => dist a (c u)^2/2) B 0) :
    Tendsto (fun t : ℝ => 2*t*deriv (fun u => log (K t a (c u))) 0)
      (𝓝[>] 0) (𝓝 (-B)) := by
  obtain ⟨r,s,hr,hs,e,he⟩ := k.split_concentration hc hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,he (ε/4) (by positivity)] with t ht hh
  change 0 < t at ht
  have hp := k.positive ht a (c 0)
  have hd := k.integrated hc (mul_pos hr ht) (mul_pos hs ht)
    (by rw [← add_mul,e,one_mul] : r*t+s*t = t) a hh
  rw [Real.dist_eq,((k.velocity_apply hc ht a).log hp.ne').deriv,sub_neg_eq_add,
    ← mul_div_assoc,div_add' _ _ _ hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  linarith [mul_pos hε hp]

end HeatKernel
end
end PolarHeat.Riemann
