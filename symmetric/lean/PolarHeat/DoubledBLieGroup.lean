/-
Intrinsic group realization for the remaining B3 multiplicity pair. No period condition is needed.
-/
import PolarHeat.SmoothSidesGroup
import PolarHeat.IntrinsicDoubleB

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
theorem Restricted.double_group {ρ : ℝ} {c : Fin (2+1) → V}
    (a : ClassicalType.Family ρ 2 0 2 c Q) :
    ∃ _ : Group X, LieGroup 𝓘(ℝ,E) ∞ X ∧ (1:X) = q.expo 0 ∧
      (∀ x : X, Isometry (fun z => x * z)) ∧ (∀ x : X, Isometry (fun z => z * x)) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨e,he⟩ := q.initial
  obtain ⟨hd,hf⟩ := R.double_basis h q e he a
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) (q.expo 0)) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨D,d⟩ := SymmetricPair.DoubleAxes.sides _ hd hf
  exact R.group_law h _ d
end
end PolarHeat.Riemann
