/-
Uniform square-root-scale volume lower bound in the same dimension as the sharp heat estimates.
-/
import PolarHeat.NeighborhoodVolume
import PolarHeat.CompactGaussian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric Module

open scoped ENNReal
open Volume

variable [MeasurableSpace X] {μ : Measure X}

open Geometry Real

theorem ProbabilityVolume.small_balls [CompactSpace X] (v : ProbabilityVolume E μ) :
    Bridge.BallLower μ (fun t => t ^ halfDim E) := by
  suffices h : ∃ c > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p, 0 < t ∧
      c * t^halfDim E ≤ μ.real (ball p (sqrt t)) by
    obtain ⟨c,hc,h⟩ := h
    exact ⟨c,hc,h.mono fun _ ht p => (ht p).2⟩
  apply compact_bound
  · intro a _ b hab t x h
    exact ⟨h.1,(mul_le_mul_of_nonneg_right hab (rpow_nonneg h.1.le _)).trans h.2⟩
  intro x
  obtain ⟨S,hs,c,hc,h⟩ := v.near_lower x
  refine ⟨S,hs,c,hc,?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht p hp
  refine ⟨ht.1,?_⟩
  have hb := h _ (Real.sqrt_pos.mpr ht.1) (sqrt_le_one.mpr ht.2.le) p hp
  rwa [sqrt_eq_rpow,← Real.rpow_mul_natCast ht.1.le,
    show 1/2 * (finrank ℝ E:ℝ) = halfDim E by unfold halfDim;ring,← sqrt_eq_rpow] at hb
end
end PolarHeat.Riemann
