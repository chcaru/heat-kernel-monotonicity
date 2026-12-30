/-
Relative endpoint-derivative estimate with an intrinsic phase on a common neighborhood of the endpoint.
-/
import PolarHeat.KernelVelocity
import PolarHeat.PhaseDerivative
import PolarHeat.PoleEstimate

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

open Metric Real Moving.Patch
theorem gradient_phase :
    ∃ (L : X → ℝ) (B : ℝ), 0 ≤ B ∧ (∀ y, |L y| ≤ B) ∧
      (∃ r > (0:ℝ), ∀ y ∈ ball (c 0) r,
        ContinuousAt L y ∧ HasDerivAt (fun s => dist y (c s)^2/2) (2 * L y) 0) ∧
      ∃ C ≥ (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y,
        |k.velocity c t y + L y * K t y (c 0) / t| ≤
          C * (K t y (c 0) + exp (-R/(4*t))) := by
  obtain ⟨G,F,Z,r,d,h⟩ := moving (E := E) (c 0)
  obtain ⟨χ,S,b⟩ := h.patch
  obtain ⟨v,hv⟩ := chart_velocity hc
  obtain ⟨n,hn⟩ := exists_nat_gt (halfDim E + 2)
  have hp : 0 ≤ halfDim E := by unfold halfDim;positivity
  obtain ⟨M,hM⟩ := b.mass k (n := n) (by linarith)
  obtain ⟨B,hB,hl⟩ := b.rate_bound b.center v
  refine ⟨_,B,hB,hl,⟨d/2,half_pos h.small,fun y hy =>
    ⟨b.rate_near b.center v hy,b.phase_derivative rfl hc.continuousAt hv hy⟩⟩,?_⟩
  obtain ⟨C,hC,R,hR,he⟩ := b.estimate k (n := n+1) (by push_cast;linarith)
    hM b.center v (by have h' : (2:ℝ) < n := by linarith
                      have : 2 < n := by exact_mod_cast h'
                      omega)
  refine ⟨C,hC,R,hR,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht h₁ y
  rw [k.velocity_chart hc h₁ hv]
  have hi := ht y
  rwa [b.base _ b.center,(chartAt E (c 0)).left_inv (mem_chart_source _ _)] at hi

end HeatKernel
end
end PolarHeat.Riemann
