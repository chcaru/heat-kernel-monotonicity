/-
Maximal flat images through an arbitrary pole correspond bijectively to maximal curvature-flat subspaces.
-/
import PolarHeat.UniqueFlatSubspace
import PolarHeat.ThroughTangent

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → X} {x : X} {S : Set X}

open Metric Set

attribute [local instance] tangentFinite

variable (s : Symmetric E X)
include s

theorem Symmetric.flat_at (x : X) (S : Set X) :
    MaximalFlat S ∧ x ∈ S ↔
      ∃! F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x), FlatAxes E x F.subtypeₗᵢ ∧
        S = axisImage E x F := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  exact R.flat_at h x S

theorem Symmetric.axis_flat (x : X) (F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x))
    (hf : FlatAxes E x F.subtypeₗᵢ) : MaximalFlat (axisImage E x F) ∧ x ∈ axisImage E x F := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  exact (R.orbit h x).all_maximal.mpr ⟨F,(R.axes_iff h x F).mp hf,R.image_eq h x F⟩

end
end PolarHeat.Riemann
