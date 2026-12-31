/-
Test strict decrease at a single pole and find an open increasing interval there at every bad time.
-/
import PolarHeat.PrescribedPole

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

theorem Symmetric.strict_at (o : X) :
    Strict K ↔ ∀ t : ℝ, 0 < t → ∀ γ : ℝ → X, γ 0 = o → Segment γ → 0 < dist o (γ 1) →
      StrictAntiOn (fun u => K t o (γ u)) (Set.Icc (0:ℝ) 1) := by
  constructor
  · intro h t ht γ he hg hd
    subst o
    exact h _ ht _ hg hd
  intro h t ht γ hg hd
  obtain ⟨e,he,hg',ha⟩ := s.move_profile k o hg
  rw [← ha t ht]
  exact h _ ht _ he hg' (by rw [← he,e.dist_eq]; exact hd)

theorem Symmetric.interval_at (o : X) {t : ℝ} (ht : 0 < t) (hn : ¬Good K t) :
    ∃ γ : ℝ → X, γ 0 = o ∧ Geodesic (dist o (γ 1)) γ ∧ Segment γ ∧ 0 < dist o (γ 1) ∧
      ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < 1 ∧ ∀ u ∈ Set.Ioo l r,
        ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun a => K t o (γ a)) d u := by
  obtain ⟨γ,hg,hs,hd,l,r,hl,he,hr,h⟩ := s.rising_interval k ht hn
  obtain ⟨e,ho,hg',ha⟩ := s.move_profile k o hs
  refine ⟨_,ho,?_,hg',?_,l,r,hl,he,hr,?_⟩
  · simpa only [Geodesic,Function.comp_apply,← ho,e.dist_eq] using hg
  · rwa [← ho,Function.comp_apply,e.dist_eq]
  exact (ha t ht).symm ▸ h

end
end PolarHeat.Riemann
