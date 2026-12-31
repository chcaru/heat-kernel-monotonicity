/-
One complete geodesic from any prescribed pole witnesses the rise for all sufficiently large times.
-/
import PolarHeat.EndpointNeighborhood

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable {K : ℝ → X → X → ℝ}

variable (s : Symmetric E X) (k : HeatKernel E μ K)
include s k

theorem Symmetric.rise_at (o : X) (h : FixedRise K) :
    ∃ γ : ℝ → X, γ 0 = o ∧ Geodesic (dist o (γ 1)) γ ∧ Segment γ ∧ 0 < dist o (γ 1) ∧
      ∃ T > (0:ℝ), ∀ t ≥ T, ∀ᶠ u in 𝓝 (1:ℝ),
        ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun a => K t o (γ a)) d u := by
  obtain ⟨γ,hg,hs,hd,T,hT,ht⟩ := s.endpoint_intervals k h
  obtain ⟨e,ho,hg',ha⟩ := s.move_profile k o hs
  refine ⟨_,ho,?_,hg',?_,T,hT,fun t hu => ?_⟩
  · simpa only [Geodesic,Function.comp_apply,← ho,e.dist_eq] using hg
  · rwa [← ho,Function.comp_apply,e.dist_eq]
  exact (ha t (hT.trans_le hu)).symm ▸ ht t hu

end
end PolarHeat.Riemann
