/-
A label-by-label equivalence between the intrinsic curvature and exponential-differential definitions of roots.
-/
import PolarHeat.RestrictedCurvature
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

theorem Symmetric.curvature_iff :
    Nonempty (Restricted E X Q L) ↔
      ∃ (x : X) (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x), CurvatureData E x A Q L := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  constructor
  · rintro ⟨q⟩
    obtain ⟨e,he⟩ := q.initial
    exact ⟨_,_,R.restricted_curvature h q e he⟩
  rintro ⟨x,A,q⟩
  exact R.curvature_restricted h x A q

end
end PolarHeat.Riemann
