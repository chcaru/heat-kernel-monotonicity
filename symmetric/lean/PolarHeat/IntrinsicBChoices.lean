/-
All possible B₃ multiplicities from the Jacobi splitting of an actual symmetric manifold.
-/
import PolarHeat.MatchedBChoices
import PolarHeat.GeometricBTie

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

include q s in
theorem Restricted.B_choices {r m u : ℝ} {f : Fin (2+1) → V}
    (a : ClassicalType.Family r u 0 m f Q) (hu : 0 < u) :
    (m = 1 ∧ ∃ n : ℕ, 0 < n ∧ (n:ℝ) = u) ∨ (m = 2 ∧ u = 2) := by
  haveI := s.compact
  obtain ⟨_,_,_,d,_⟩ := q.presentation s
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨e,he⟩ := q.initial
  let x := q.expo 0
  let M := R.pair h x
  let F := (e.toLinearIsometry.comp q.J.axis).range
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  have hf : M.Flat F := R.intrinsic_flat h q e he
  haveI := M.root_finite hf
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  obtain ⟨r⟩ := R.roots_agree h q e he
  exact M.B_choices hf d.central.toSimple r a hu
end
end PolarHeat.Riemann
