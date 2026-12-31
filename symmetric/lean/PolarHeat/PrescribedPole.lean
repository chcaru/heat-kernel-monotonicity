/-
Move the entire spatial heat profile of a minimizing segment to any prescribed pole.
-/
import PolarHeat.BadInterval
import PolarHeat.AssertionIsometry
import PolarHeat.HeatIsometry
import PolarHeat.SmoothSymmetries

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

theorem Symmetric.move_profile (o : X) {γ : ℝ → X} (hg : Segment γ) :
    ∃ e : X ≃ᵢ X, e (γ 0) = o ∧ Segment (e ∘ γ) ∧
      ∀ t, 0 < t → (fun u => K t o (e (γ u))) = fun u => K t (γ 0) (γ u) := by
  haveI := s.compact
  haveI := s.connected
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨e,he⟩ := s.transitive (γ 0) o
  refine ⟨e,he,map_segment e hg,fun t ht => ?_⟩
  funext u
  rw [← he]
  exact ((k.invariant E e k).2 t ht _ _).symm

theorem Symmetric.good_at (o : X) (t : ℝ) :
    Good K t ↔ 0 < t ∧ ∀ γ : ℝ → X, γ 0 = o → Segment γ →
      AntitoneOn (fun u => K t o (γ u)) (Set.Icc (0:ℝ) 1) := by
  constructor
  · exact fun h => ⟨h.1,fun γ e hg => e ▸ h.2 _ hg⟩
  rintro ⟨ht,h⟩
  refine ⟨ht,fun γ hg => ?_⟩
  obtain ⟨e,he,hg',ha⟩ := s.move_profile k o hg
  rw [← ha t ht]
  exact h _ he hg'

end
end PolarHeat.Riemann
