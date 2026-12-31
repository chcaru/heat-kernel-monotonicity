/-
Apply the flat chart at the prescribed pole, using the time-one endpoint of the geodesic equation in every direction.
-/
import PolarHeat.AxesAtPole
import PolarHeat.ThroughTangent

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    {x : X} {A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x} {P : V → X}
    (s : Symmetric E X)
open Real Geometry Module
include s

omit [FiniteDimensional ℝ V] in
theorem Symmetric.axis_endpoint (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x) :
    ∃! P : V → X, ∀ v, Endpoint E x (A v) (P v) := by
  letI := s.compact
  letI := s.manifold
  letI := s.distance
  letI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  refine ⟨fun v => R.Exp h x (A v),fun v => (R.endpoint h x (A v)).mpr rfl,?_⟩
  exact fun _ g => funext fun v => (R.endpoint h x (A v)).mp (g v)

omit [FiniteDimensional ℝ V] in
theorem Symmetric.fit_axes (q : CurvatureData E x A Q Λ)
    (j : ∀ v, Endpoint E x (A v) (P v)) :
    ∃ p : Restricted E X Q Λ, p.expo 0 = x ∧ (fun v => p.expo (p.J.axis v)) = P := by
  letI := s.compact
  letI := s.manifold
  letI := s.distance
  letI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨p,he,hg⟩ := R.axes_at_pole h x A q
  exact ⟨p,he,(s.axis_endpoint A).unique hg j⟩

end
end PolarHeat.Riemann
