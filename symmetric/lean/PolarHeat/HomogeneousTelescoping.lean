/-
Gaussian iteration converges uniformly on the whole compact manifold for every continuous initial datum.
-/
import PolarHeat.HomogeneousLimitData
import PolarHeat.Canonical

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

variable (h : ∀ x y : X, ∃ e : X ≃ᵢ X, e x = y)
include h

theorem walk_uniform (hf : Continuous f) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, |Walk.walk μ t n f p - action μ K f t p| < ε := by
  haveI := k.volume.1
  haveI := k.support
  obtain ⟨C,d⟩ := k.walk_error h
  filter_upwards [(Walk.interval_steps ht).eventually
    ((k.uniform_measure h).iter k.walk_semigroup d hf (show 0 < ε/2/t by positivity))] with n hn p
  have hh := hn (n+1) p
  rw [Nat.cast_succ,div_mul_cancel₀ _ (by positivity),mul_div_cancel₀ _ ht.ne'] at hh
  exact hh.trans_lt (half_lt_self he)

theorem walk_recovery : Walk.Limit μ K ∧ Canonical K := by
  haveI := k.volume.1
  haveI := k.support
  obtain ⟨C,d⟩ := k.walk_error h
  have hh := (k.uniform_measure h).heat k.walk_semigroup d
  obtain ⟨ν,_,_,hu,hv⟩ := hh.2
  obtain rfl := (k.uniform_measure h).unique hu
  refine ⟨hv,?_⟩
  unfold Canonical
  rw [← BorelSpace.measurable_eq (α := X)]
  exact hh

end HeatKernel

end
end PolarHeat.Riemann
