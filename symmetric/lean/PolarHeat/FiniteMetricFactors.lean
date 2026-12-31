/-
Finite products of metric spaces satisfying a prescribed factor condition.
-/
import PolarHeat.EuclideanProduct

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

variable {ι : Type} [Fintype ι] {X : Type} [MetricSpace X]
    {Y : ι → Type} [∀ i, MetricSpace (Y i)]

def Factors (P : ∀ Z : Type, [MetricSpace Z] → Prop) (X : Type) [MetricSpace X] :=
  ∃ (κ : Type) (_ : Fintype κ) (A : κ → Type) (_ : ∀ i, MetricSpace (A i))
    (_ : MetricProduct X A), ∀ i, P (A i)

variable {P Q : ∀ Z : Type, [MetricSpace Z] → Prop}

theorem one (h : P X) : Factors P X := by
  let e : X ≃ (Unit → X) := ⟨fun x _ => x,fun f => f (),fun _ => rfl,fun _ => rfl⟩
  refine ⟨Unit,inferInstance,fun _ => X,fun _ => inferInstance,⟨e,?_⟩,fun _ => h⟩
  intro x y
  simp [e]

theorem Factors.move (h : Factors P X) {Z : Type} [MetricSpace Z] (e : Z ≃ᵢ X) :
    Factors P Z := by
  obtain ⟨κ,k,A,m,f,b⟩ := h
  refine ⟨κ,k,A,m,⟨e.toEquiv.trans f.e,?_⟩,b⟩
  intro x y
  rw [← e.dist_eq x y,f.pythagoras]
  rfl
end FlatBlocks
end
end PolarHeat
