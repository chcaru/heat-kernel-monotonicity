/-
On a compact symmetric manifold every metric segment is the restriction of a complete solution minimizing the actual Riemannian length.
-/
import PolarHeat.ShortestGeodesic
import PolarHeat.ClassicalGeodesic

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {γ : ℝ → X} (s : Symmetric E X)

namespace Affine
open scoped unitInterval

include s

theorem extend (hg : Segment γ) :
    ∃ c : ℝ → X, Shortest E c ∧ Set.EqOn c γ I := by
  letI := s.compact
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨v,hv,he⟩ := R.straight h hg
  let c (u : ℝ) := R.Exp h (γ 0) (u • v)
  have ha : Set.EqOn c γ I := fun u hu => (he u hu).symm
  have h₀ : c 0 = γ 0 := ha (by simp)
  have h₁ : c 1 = γ 1 := ha (by simp)
  refine ⟨c,shortest.mpr ⟨?_,?_⟩,ha⟩
  · rw [h₀,h₁,← hv]
    exact R.geodesic h (γ 0) v
  intro a ha' b hb'
  rw [h₀,h₁,ha ha',ha hb',hg a ha' b hb']

end Affine

end
end PolarHeat.Riemann
