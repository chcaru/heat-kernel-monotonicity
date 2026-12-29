/-
Two active orthogonal roots use the entire budget of squared length unless a cut is possible.
-/
import PolarHeat.RootProjection

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

omit [Fintype ι]

def Tight (R : ι → Factor V) (z : V) : Prop :=
  ∀ i, touched R z i → ‖z‖ ^ 2 ≤ 2 * ‖part R z i‖ ^ 2

namespace Periods

variable (p : Periods R L Q)
include p

theorem tight_pair (ht : Tight R z) (hi : touched R z i) (hj : touched R z j)
    (h : ⟪(R i).a,(R j).a⟫ = 0) :
    z = part R z i + part R z j ∧ ‖part R z i‖ ^ 2 = ‖part R z j‖ ^ 2 := by
  have he : ‖z - (part R z i + part R z j)‖ ^ 2 =
      ‖z‖ ^ 2 - ‖part R z i‖ ^ 2 - ‖part R z j‖ ^ 2 := by
    rw [norm_sub_sq_real,norm_add_sq_real,inner_add_right,part_orthogonal h,
      real_inner_comm (part R z i),real_inner_comm (part R z j),p.perpendicular,p.perpendicular]
    ring
  have hg := sq_nonneg ‖z - (part R z i + part R z j)‖
  have hu := ht i hi
  have hv := ht j hj
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),by linarith⟩

lemma unique_axis (hc : CentralValues R z) (hi : touched R z i) (hj : touched R z j)
    (he : part R z i = part R z j) : i = j := by
  have hl := congrArg (fun x : V => ‖x‖ ^ 2) he
  rw [hi.length hc,hj.length hc,p.length,p.length] at hl
  have hh := inv_injective hl
  have hz : (‖(R j).a‖ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (p.pos_sq _).ne'
  apply p.distinct
  rcases hi.value hc with e|e <;> rcases hj.value hc with d|d <;>
    rw [e,d,axis,axis,hh] at he
  · exact Or.inl (smul_right_injective V hz he)
  · exact Or.inr (smul_right_injective V hz (by simpa only [smul_neg] using he))
  · rw [neg_eq_iff_eq_neg] at he
    exact Or.inr (smul_right_injective V hz (by simpa only [smul_neg] using he))
  exact Or.inl (smul_right_injective V hz (neg_injective he))

theorem isolated_of_pair (ht : Tight R z) (hc : CentralValues R z)
    (hi : touched R z i) (hj : touched R z j) (hd : ¬linked R i j) :
    isolated R i := by
  intro k hki
  by_contra e
  have hl : linked R i k := Relation.EqvGen.rel _ _ e
  have hk : ¬linked R k j := fun h => hd (hl.join h)
  have hs := (p.tight_pair ht hi hj (orthogonal hd)).1
  have ha : touched R z k := by
    unfold touched
    conv_lhs => rhs; rw [hs]
    rw [inner_add_right,part_disjoint hk,add_zero,part,axis,real_inner_smul_right,
      real_inner_smul_right,real_inner_comm (R i).a]
    exact mul_ne_zero hi (mul_ne_zero (inv_ne_zero (p.pos_sq i).ne') e)
  have hb := (p.tight_pair ht ha hj (orthogonal hk)).1
  exact hki (p.unique_axis hc ha hi (add_right_cancel (hb.symm.trans hs)))

end Periods
end
end PolarHeat.Deck
