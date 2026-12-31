/-
The coordinate-free metric definition of a complete Euclidean flat implies smoothness.
-/
import PolarHeat.LinearPlaneImage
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

theorem Symmetric.flat_smooth (hf : FlatMap f) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ f := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  let q := R.orbit h (f 0)
  obtain ⟨d⟩ := q.normal
  obtain ⟨r,p⟩ := SymmetricPair.Orbit.Plane.choose_radius d hf rfl
  obtain ⟨A,ha⟩ := p.exponential hf
  have he : f = R.Exp h (f 0) ∘ A := funext ha
  exact he.symm ▸ (R.Exp_smooth h (f 0)).comp
    (contMDiff_iff_contDiff.mpr A.toContinuousLinearMap.contDiff)

end
end PolarHeat.Riemann
