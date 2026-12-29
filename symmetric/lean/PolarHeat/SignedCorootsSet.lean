/-
Coroot arithmetic from integral periods and finite reflection invariance.
-/
import PolarHeat.RootRestriction
import PolarHeat.Mirror
import PolarHeat.Alcove

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L Q : Submodule ℤ V} {x y z : V}


def Weyl (R : ι → Factor V) : Prop := ∀ i, InvariantMass R (Mirror.mk (R i).a 0).linear

def both (R : ι → Factor V) : Set V :=
  {v | ∃ i, v = corootOf (R i).a ∨ v = -corootOf (R i).a}

namespace both

omit [Fintype ι] in
lemma span : Submodule.span ℤ (both R) = corootSpan R := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (coroot_le.mpr ?_)
  · rintro _ ⟨i,h|h⟩ <;> rw [h]
    · exact coroot_le.mp le_rfl i
    exact Submodule.neg_mem _ (coroot_le.mp le_rfl i)
  exact fun i => Submodule.subset_span ⟨i,Or.inl rfl⟩

omit [Fintype ι] in
lemma neg (h : x ∈ both R) : -x ∈ both R := by
  obtain ⟨i,rfl|rfl⟩ := h
  · exact ⟨i,Or.inr rfl⟩
  exact ⟨i,Or.inl (neg_neg _)⟩

omit [Fintype ι] in
lemma nz (h : CentralForm R L) (hx : x ∈ both R) : x ≠ 0 := by
  obtain ⟨i,rfl|rfl⟩ := hx <;> simp [corootOf,h.nonzero i]

lemma map (h : CentralForm R L) (w : Weyl R) (i j : ι) :
    (Mirror.mk (R i).a 0).linear (corootOf (R j).a) ∈ both R := by
  obtain ⟨e,he⟩ := h.permutes (w i)
  refine ⟨e j,?_⟩
  let T := (Mirror.mk (R i).a 0).linear
  have hh : T (corootOf (R j).a) = corootOf (T (R j).a) := by
    rw [corootOf,corootOf,map_smul,T.norm_map]
  rw [show (Mirror.mk (R i).a 0).linear = T from rfl,hh]
  rcases (he j).2 with he|he
  · exact Or.inl (congrArg corootOf he)
  right
  rw [show T (R j).a = -(R (e j)).a from he]
  simp [corootOf]

end both
end
end PolarHeat
