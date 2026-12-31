/-
Restricted root sets from the curvature operator. No index set, multiplicity or positivity convention is chosen.
-/
import PolarHeat.CurvatureDegree
import PolarHeat.ReadRootShape

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (s : Symmetric E X) {x : X} {A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x}
    (q : CurvatureData E x A Q Λ)

attribute [local instance] tangentFinite

open Deck

/-- The unweighted restricted roots, including both signs. -/
def restrictedRoots (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] (x : X)
    (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x) : Set V :=
  {a | a ≠ 0 ∧ ∃ z ∈ JointVectors E x A a, z ≠ 0}

omit [Fintype ι] in
include q in
theorem CurvatureData.support_eq :
    restrictedRoots E x A = Dynkin.roots Q := by
  ext a
  constructor
  · intro ha
    exact (q.roots a ha.1).mp ha.2
  intro ha
  have hn : a ≠ 0 := by
    obtain ⟨i,rfl|rfl⟩ := ha <;> simp [q.nonzero i]
  exact ⟨hn,(q.roots a hn).mpr ha⟩

include s q in
theorem Symmetric.root_data (i : CoverCriterion.CompactIrreducible E X) :
    Dynkin.System Q ∧ Dynkin.Signed.Tie Q ∧ CentralForm Q Λ := by
  haveI : FiniteDimensional ℝ V := FiniteDimensional.of_injective A.toLinearMap A.injective
  have h := s.curvature_iff.mpr ⟨x,A,q⟩
  have r : Realizes X Q Λ := ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,s,h⟩
  have a := r.system (r.irreducible_iff.mp ((CoverCriterion.irreducible s).mpr i))
  obtain ⟨p⟩ := h
  obtain ⟨g,_,_,b,-⟩ := p.presentation s
  exact ⟨a,p.tie s a,b.central⟩

end
end PolarHeat.Riemann
