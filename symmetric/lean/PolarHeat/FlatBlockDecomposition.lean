/-
Flatten the inductive orthogonal sum into a finite family with integral decompositions.
-/
import PolarHeat.FlatInclusion

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open Deck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {L : Submodule ℤ V} {S : ι → Submodule ℤ V}

structure Family (L : Submodule ℤ V) (S : ι → Submodule ℤ V) : Prop where
  block : ∀ i, Block (S i)
  le : ∀ i, S i ≤ L
  orth : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, ⟪x,y⟫ = 0
  integral : ∀ x ∈ L, ∃ u : ι → V, (∀ i, u i ∈ S i) ∧ ∑ i, u i = x

theorem family (h : FlatList L) :
    ∃ (κ : Type) (_ : Fintype κ) (T : κ → Submodule ℤ V), Family L T := by
  induction h with
  | empty =>
    refine ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,fun i => i.elim,fun i => i.elim,?_⟩
    intro x hx
    exact ⟨Empty.elim,fun i => i.elim,by simp [show x = 0 from hx]⟩
  | @cons M A B e b _ ih =>
    obtain ⟨κ,k,T,p⟩ := ih
    let U : Option κ → Submodule ℤ V := fun i => i.elim A T
    refine ⟨Option κ,inferInstance,U,?_,?_,?_,?_⟩
    · rintro (_|i)
      · exact b
      exact p.block i
    · rintro (_|i)
      · exact e.le
      exact (p.le i).trans e.symm.le
    · rintro (_|i) (_|j) h
      · exact (h rfl).elim
      · exact fun x hx y hy => e.ortho _ hx _ (p.le j hy)
      · exact fun x hx y hy => e.symm.ortho _ (p.le i hx) _ hy
      exact p.orth i j (fun h' => h (by rw [h']))
    intro x hx
    rw [e.eq] at hx
    obtain ⟨a,ha,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u,hu,rfl⟩ := p.integral y hy
    refine ⟨fun i => i.elim a u,?_,by rw [Fintype.sum_option]; rfl⟩
    rintro (_|i)
    · exact ha
    exact hu i
end FlatBlocks
end
end PolarHeat
