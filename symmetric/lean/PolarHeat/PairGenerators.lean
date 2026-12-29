/-
The only permitted mixed generators are sign choices on pairs of identical rank-one factors.
-/
import PolarHeat.CurvatureSupport

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

structure Match (R : ι → Factor V) (i j : ι) : Prop where
  ne : i ≠ j
  left : isolated R i
  right : isolated R j
  length : ‖(R i).a‖ ^ 2 = ‖(R j).a‖ ^ 2
  multiplicity : (R i).m = (R j).m

def valid (R : ι → Factor V) (z : V) : Prop :=
  single R z ∨ ∃ i j, Match R i j ∧ ∃ u v,
    (u = axis R i ∨ u = -axis R i) ∧ (v = axis R j ∨ v = -axis R j) ∧ z = u + v

def allowed (R : ι → Factor V) (L : Submodule ℤ V) :=
  Submodule.span ℤ {z | z ∈ L ∧ valid R z}

namespace Periods

variable (p : Periods R L Q)
include p

theorem matching (ht : Tight R z) (hc : CentralValues R z) (h : Normal R z)
    (hi : touched R z i) (hj : touched R z j) (hd : ¬linked R i j) :
    Match R i j := by
  have ha := p.isolated_of_pair ht hc hi hj hd
  have hb := p.isolated_of_pair ht hc hj hi (fun e => hd e.rev)
  have he := (p.tight_pair ht hi hj (orthogonal hd)).2
  rw [hi.length hc,hj.length hc,p.length,p.length] at he
  have he' := inv_injective he
  obtain ⟨b,hb'⟩ := h.parallel (fun e => hi (by rw [e,inner_zero_right]))
  have hr := (ha.rate hi hb').trans (hb.rate hj hb').symm
  rw [he'] at hr
  refine ⟨?_,ha,hb,he',mul_right_cancel₀ (p.pos_sq j).ne' hr⟩
  rintro rfl
  exact hd (Relation.EqvGen.refl _)

theorem generator (ht : Tight R z) (hc : CentralValues R z) (h : Normal R z) :
    valid R z := by
  by_cases he : euclidean R z
  · exact Or.inl (Or.inl he)
  obtain ⟨i,hi⟩ := not_forall.mp he
  by_cases ha : ∀ j, touched R z j → linked R i j
  · exact Or.inl (Or.inr ⟨i,p.support h hi ha⟩)
  push Not at ha
  obtain ⟨j,hj,hd⟩ := ha
  have hi' : touched R z i := hi
  exact Or.inr ⟨i,j,p.matching ht hc h hi hj hd,_,_,hi'.value hc,hj.value hc,
    (p.tight_pair ht hi hj (orthogonal hd)).1⟩

omit [Fintype ι] in
lemma sub_allowed : Q ≤ allowed R L :=
  p.cover.trans (Submodule.span_mono fun _ he => ⟨he.1,Or.inl he.2⟩)

end Periods

omit [Fintype ι] in
lemma allowed_le : allowed R L ≤ L := Submodule.span_le.mpr fun _ h => h.1
end
end PolarHeat.Deck
