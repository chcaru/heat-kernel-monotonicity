/-
Every maximal flat has an unweighted entry and a unique period lattice. Every such entry is correct.
-/
import PolarHeat.SheetsAtPole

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

include s

theorem Symmetric.shape_on_axes (i : CoverCriterion.CompactIrreducible E X)
    (h : FlatAxes E x A) :
    Nonempty (Dynkin.Shape (restrictedRoots E x A)) ∧
      ∃! L : Submodule ℤ V, ∀ v, v ∈ L ↔ Endpoint E x (A v) x := by
  haveI : FiniteDimensional ℝ V := FiniteDimensional.of_injective A.toLinearMap A.injective
  obtain ⟨ι,_,P,L,b⟩ := s.on_axes h
  rw [b.support_eq]
  obtain ⟨c⟩ := s.entry_on_axes i b
  exact ⟨Dynkin.shape_exists (s.root_data b i).1.toArrangement c,L,b.periods,
    fun _ e => Submodule.ext fun v => (e v).trans (b.periods v).symm⟩

include q in
theorem Symmetric.shape_read (i : CoverCriterion.CompactIrreducible E X)
    (k : Dynkin.Shape (restrictedRoots E x A)) :
    ∃ c : Cartan Q, c.Listed Λ ↔ k.Listed Λ (Nat.card (FundamentalGroup X x)) := by
  haveI : FiniteDimensional ℝ V := FiniteDimensional.of_injective A.toLinearMap A.injective
  obtain ⟨f,t,b⟩ := s.root_data q i
  revert k
  rw [q.support_eq]
  intro k
  exact k.read f t b (s.index_on_axes q i).2

end
end PolarHeat.Riemann
