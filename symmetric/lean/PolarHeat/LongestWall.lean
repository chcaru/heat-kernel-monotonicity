/-
Strict bounds on the other wall coordinates of the half-coroot.
-/
import PolarHeat.LongestCoupling

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {ξ w : V}

theorem Longest.axis_lt (hi : Longest R z i) (p : Periods R L Q) (hj : j ≠ i) :
    |⟪(R j).a,axis R i⟫| < 1 := by
  by_cases h : linked R i j
  · have ha := pow_le_pow_left₀ (norm_nonneg _) (hi.2 j i hi.1 h) 2
    have hs : (R j).a - (R i).a ≠ 0 := sub_ne_zero.mpr fun e => hj (p.distinct j i (.inl e))
    have ht : (R j).a + (R i).a ≠ 0 :=
      fun e => hj (p.distinct j i (.inr (eq_neg_of_add_eq_zero_left e)))
    have h₁ := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hs)
    have h₂ := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ht)
    rw [norm_sub_sq_real] at h₁
    rw [norm_add_sq_real] at h₂
    rw [axis,real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr (p.pos_sq i)),
      inv_mul_lt_iff₀ (p.pos_sq _),mul_one,abs_lt]
    constructor <;> linarith
  simp [axis,real_inner_smul_right,orthogonal (show ¬linked R j i from fun e => h e.rev)]

theorem Longest.part_lt (hi : Longest R z i) (p : Periods R L Q) (hc : CentralValues R z)
    (hj : j ≠ i) : |⟪(R j).a,part R z i⟫| < 1 := by
  rcases hi.1.value hc with e|e
  · rw [e]; exact hi.axis_lt p hj
  rw [e,inner_neg_right,abs_neg]
  exact hi.axis_lt p hj

end
end PolarHeat.Deck
