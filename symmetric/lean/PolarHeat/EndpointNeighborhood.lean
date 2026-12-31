/-
A late endpoint rise persists on an open neighborhood after smooth geodesic continuation.
-/
import PolarHeat.StrictAtPole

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

theorem Symmetric.endpoint_intervals (h : FixedRise K) :
    ∃ γ : ℝ → X, Geodesic (dist (γ 0) (γ 1)) γ ∧ Segment γ ∧ 0 < dist (γ 0) (γ 1) ∧
      ∃ T > (0:ℝ), ∀ t ≥ T, ∀ᶠ u in 𝓝 (1:ℝ),
        ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun a => K t (γ 0) (γ a)) d u := by
  obtain ⟨γ,_,hs,hn,T,hT,h⟩ := h
  obtain ⟨c,hg,hm,he,hd⟩ := s.track k hs
  have h₀ : c 0 = γ 0 := he (by simp)
  have h₁ : c 1 = γ 1 := he (by simp)
  refine ⟨c,hg,hm,by rwa [h₀,h₁],T,hT,fun t ht => ?_⟩
  obtain ⟨d,hp,hf⟩ := h t ht
  have ha := hd t (hT.trans_le ht)
  have hb := ha.differentiable (by norm_num)
  have hc : HasDerivWithinAt (fun a => K t (c 0) (c a)) d (Set.Icc 0 1) 1 :=
    hf.hasDerivWithinAt.congr (fun a h => by rw [h₀,he h]) (by rw [h₀,h₁])
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) 1 (by simp)
  rw [← hc.derivWithin hu,(hb 1).derivWithin hu] at hp
  filter_upwards [(ha.continuous_deriv (by norm_num)).continuousAt.eventually
    (lt_mem_nhds hp)] with u h using ⟨_,h,(hb u).hasDerivAt⟩

end
end PolarHeat.Riemann
