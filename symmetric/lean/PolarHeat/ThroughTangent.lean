/-
Existence of a maximal curvature-flat tangent subspace through each tangent vector at every pole.
-/
import PolarHeat.EveryFlatAxes
import PolarHeat.IntrinsicExponential
import PolarHeat.MetricReflections

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

open Real PDE Module

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι]

variable (s : Symmetric E X) {L : Submodule ℤ V} {Q : ι → Factor V}

include s

theorem Symmetric.through_axes (x : X) (z : TangentSpace 𝓘(ℝ,E) x) :
    ∃ F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x), z ∈ F ∧ FlatAxes E x F.subtypeₗᵢ := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨F,hz,hf⟩ := (R.pair h x).flat_through z
  refine ⟨F,hz,(R.flat_iff h x F.subtypeₗᵢ).mpr ?_⟩
  change (R.pair h x).Flat F.subtype.range
  rwa [Submodule.range_subtype]

theorem Symmetric.on_axes {x : X} {A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x}
    (hf : FlatAxes E x A) :
    ∃ (κ : Type) (_ : Fintype κ) (P : κ → Factor V) (Λ : Submodule ℤ V),
      CurvatureData E x A P Λ := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  exact R.data_on_axes h x A hf

end
end PolarHeat.Riemann
