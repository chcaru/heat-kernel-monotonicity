/-
Control of each unnormalized Gaussian by a doubled-time heat kernel on any compact homogeneous manifold.
-/
import PolarHeat.GlobalPoleEstimate
import PolarHeat.ComparisonLower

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

open Metric

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

open Real Bridge
namespace HeatKernel
include k

theorem homogeneous_control (h : ∀ x y : X, ∃ e : X ≃ᵢ X, e x = y) :
    ∃ A C, 0 < C ∧ Walk.Control K A C := by
  obtain ⟨m,hm,C,hC,he⟩ := k.homogeneous_estimate h
  obtain ⟨a,ha,hb⟩ := k.broadened
  refine ⟨fun t => t^(-halfDim E)/m,(C*a+1)/m,by positivity,?_⟩
  filter_upwards [he,hb,self_mem_nhdsWithin] with t ht h₁ (hp : 0 < t) p y
  let W := comparisonWeight (halfDim E) t (dist p y ^ 2)
  have hW : W = t^(-halfDim E) * Walk.bump t p y := rfl
  rw [div_mul_eq_mul_div,← hW,← mul_div_cancel_right₀ (K t p y) hm.ne',← sub_div,
    abs_div,abs_of_pos hm,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hm]
  have hk := k.nonneg (show 0 < 2*t by positivity) p y
  have hl : (t+dist p y ^ 2)*W ≤ a*t*K (2*t) p y := h₁ p y
  refine (ht p y).trans ?_
  change C*(t+dist p y ^ 2)*W + t*t ≤ _
  linarith only [mul_le_mul_of_nonneg_left hl hC.le,mul_nonneg hp.le hk,
    show 0 ≤ C*a*t*t by positivity]

end HeatKernel

end
end PolarHeat.Riemann
