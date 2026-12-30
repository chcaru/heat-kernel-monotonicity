/-
Identify every real B3 manifold with even periods, including the tie and cancellation cases.
-/
import PolarHeat.IntrinsicGrassmannMap
import PolarHeat.IntrinsicBChoices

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
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable {D : Submodule ℤ V}

open Real
include q s in
theorem Restricted.oriented_grassmann {ρ : ℝ} {n : ℕ} {c : Fin (2+1) → V}
    (a : ClassicalType.Family ρ n 0 1 c Q) (hn : 0 < n)
    (hl : Λ = ClassicalType.even c) :
    ∃ L : q.J.E ≃ₗ[ℝ] ThreePlane.Tangent n,
      ThreePlane.Describes (π^2 * ρ⁻¹) q.expo L ∧
      ∀ x, L (q.J.axis x) = ThreePlane.axes n (fun i => π * ClassicalType.entry ρ c x i) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨e,he⟩ := q.initial
  exact R.real_grassmann h q e he a hn hl
end
end PolarHeat.Riemann
