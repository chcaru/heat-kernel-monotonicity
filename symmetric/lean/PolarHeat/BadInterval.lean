/-
The open interval of positive derivative at each bad time, including bad times away from asymptotic regimes.
-/
import PolarHeat.ClassicalGeodesic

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

/-- At each bad time a complete minimizing arc has an open interval
strictly inside the arc on which the spatial derivative is positive. -/
theorem Symmetric.rising_interval {t : ℝ} (ht : 0 < t) (hn : ¬Good K t) :
    ∃ c : ℝ → X, Geodesic (dist (c 0) (c 1)) c ∧ Segment c ∧ 0 < dist (c 0) (c 1) ∧
      ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < 1 ∧ ∀ u ∈ Set.Ioo l r,
        ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun a => K t (c 0) (c a)) d u := by
  have h : ¬ ∀ γ : ℝ → X, Segment γ →
      AntitoneOn (fun u => K t (γ 0) (γ u)) (Set.Icc (0:ℝ) 1) :=
    fun h => hn ⟨ht,h⟩
  obtain ⟨γ,hg⟩ := not_forall.mp h
  obtain ⟨h₁,h₂⟩ := Classical.not_imp.mp hg
  unfold AntitoneOn at h₂
  push Not at h₂
  obtain ⟨a,ha,b,hb,hab,hr⟩ := h₂
  obtain ⟨c,hc,hm,he,hd⟩ := s.track k h₁
  let f (u : ℝ) := K t (c 0) (c u)
  have hi : f a < f b := by
    unfold f
    rw [he ha,he hb,he (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)]
    exact hr
  have hlt := hab.lt_of_ne (fun h => hi.ne (congrArg f h))
  obtain ⟨u,hu,hv⟩ := exists_deriv_eq_slope f hlt (hd t ht).continuous.continuousOn
    ((hd t ht).differentiable (by norm_num)).differentiableOn
  have hp : 0 < deriv f u := hv.symm ▸ div_pos (sub_pos.mpr hi) (sub_pos.mpr hlt)
  have hf := ((hd t ht).continuous_deriv (by norm_num)).continuousAt.eventually (lt_mem_nhds hp)
  obtain ⟨l,r,⟨hl,hr'⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hf.and (Ioo_mem_nhds (ha.1.trans_lt hu.1) (hu.2.trans_le hb.2)))
  refine ⟨c,hc,hm,?_,(u+l)/2,(u+r)/2,?_,?_,?_,?_⟩
  · by_contra! hz
    have h₀ : c a = c b := dist_eq_zero.mp (by
      rw [hm a ha b hb,le_antisymm hz dist_nonneg,mul_zero])
    exact hi.ne (congrArg (K t (c 0)) h₀)
  · exact (hs (a := (u+l)/2) ⟨by linarith,by linarith⟩).2.1
  · linarith
  · exact (hs (a := (u+r)/2) ⟨by linarith,by linarith⟩).2.2
  intro w hw
  exact ⟨_,(hs (a := w) ⟨by linarith [hw.1],by linarith [hw.2]⟩).1,
    ((hd _ ht).differentiable (by norm_num) w).hasDerivAt⟩
end
end PolarHeat.Riemann
