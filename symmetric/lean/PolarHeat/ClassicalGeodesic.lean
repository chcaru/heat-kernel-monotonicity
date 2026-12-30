/-
Realize any segment in a complete geodesic and preserve the endpoint derivative of a late rise.
-/
import PolarHeat.ClassicalWalk
import PolarHeat.PaperQuantifiers
import PolarHeat.EventualRise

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

theorem Symmetric.track {γ : ℝ → X} (hg : Segment γ) :
    ∃ c : ℝ → X, Geodesic (dist (c 0) (c 1)) c ∧ Segment c ∧
      Set.EqOn c γ (Set.Icc (0:ℝ) 1) ∧ ∀ t, 0 < t →
        ContDiff ℝ 2 (fun a => K t (c 0) (c a)) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨v,hv,he⟩ := R.straight h hg
  let c (u : ℝ) := R.Exp h (γ 0) (u • v)
  have ha : Set.EqOn c γ (Set.Icc (0:ℝ) 1) := fun u hu => (he u hu).symm
  have h₀ : c 0 = γ 0 := ha (by simp)
  have h₁ : c 1 = γ 1 := ha (by simp)
  refine ⟨c,?_,?_,ha,?_⟩
  · rw [h₀,h₁,← hv]
    exact R.geodesic h (γ 0) v
  · intro r hr u hu
    rw [h₀,h₁,ha hr,ha hu,hg r hr u hu]
  intro t ht
  have hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c :=
    (R.Exp_smooth h (γ 0)).comp (contMDiff_iff_contDiff.mpr
      (contDiff_id.smul contDiff_const))
  have hh : (fun a => K t (c 0) (c a)) = (fun y => K t y (c 0)) ∘ c :=
    funext fun a => (s.fundamental k).2.1 _ ht _ _
  rw [hh]
  exact ((k.trial (c 0)).twice _ ht).comp hc

theorem Symmetric.fixed (h : LastingRise K) : FixedRise K := by
  obtain ⟨γ,hg,hg',hr⟩ := h
  obtain ⟨c,hc,hm,he,hd⟩ := s.track k hg
  have h₀ : c 0 = γ 0 := he (by simp)
  have h₁ : c 1 = γ 1 := he (by simp)
  obtain ⟨T,ht⟩ := eventually_atTop.1 hr
  refine ⟨c,hc,hm,by rwa [h₀,h₁],max T 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro t hp
  obtain ⟨d,hd',hder⟩ := ht t ((le_max_left _ _).trans hp)
  have ha := ((hd t (zero_lt_one.trans_le ((le_max_right _ _).trans hp))).differentiable
    (by norm_num) 1).hasDerivAt
  have hh : HasDerivWithinAt (fun a => K t (c 0) (c a)) d (Set.Icc 0 1) 1 :=
    hder.hasDerivWithinAt.congr (fun a h => by rw [h₀,he h]) (by rw [h₀,h₁])
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) 1 (by simp)
  exact ⟨d,hd',by rw [← hh.derivWithin hu,ha.hasDerivWithinAt.derivWithin hu];exact ha⟩
end
end PolarHeat.Riemann
