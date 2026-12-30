/-
Multiplicity transport on a simple edge and the odd-pairing obstruction to doubling.
-/
import PolarHeat.OrientedBonds

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace System
variable (h : System R)
include h

theorem single (ha : a ∈ roots R) (hb : b ∈ roots R) (he : link a b = 1) :
    Bond a b 1 := by
  have ht := h.bond ha hb (t := 1) (by linarith) (by rw [he];norm_num) (by decide)
  simp only [Nat.cast_one] at ht
  exact ht.elim id Bond.flip

theorem odd (ha : a ∈ roots R) (hb : b ∈ roots R) (he : height a b = -1 ∨ height a b = -3) :
    (2:ℝ) • a ∉ roots R := by
  intro h2
  have hd : height ((2:ℝ) • a) b = height a b / 2 := by
    rw [height_eq,height_eq,real_inner_smul_right,norm_smul,Real.norm_of_nonneg two_pos.le]
    have := norm_ne_zero_iff.mpr (h.ne ha)
    field_simp
  obtain ⟨n,hn⟩ := h.integral _ h2 _ hb
  have he' : 2*n = -1 ∨ 2*n = (-3:ℤ) := by
    suffices (2:ℝ)*n = -1 ∨ (2:ℝ)*n = -3 by exact_mod_cast this
    rw [← hn,hd]
    rcases he with e|e
    · left;linarith
    right;linarith
  omega

theorem swap (ha : a ∈ roots R) (hb : b ∈ roots R) (he : Bond a b 1) :
    mult R a = mult R b := by
  have h1 := h.invariant ha b
  have h2 := h.invariant hb a
  rw [reflect_eq,he.1,neg_one_smul,sub_neg_eq_add,add_comm] at h1
  rw [reflect_eq,he.2,neg_one_smul,sub_neg_eq_add] at h2
  exact h2.symm.trans h1

theorem pair_data (ha : a ∈ roots R) (hb : b ∈ roots R) (he : Bond a b 1) :
    ‖a‖^2 = ‖b‖^2 ∧ 2 * ⟪a,b⟫ = -‖a‖^2 ∧ mult R a = mult R b ∧
      (2:ℝ) • a ∉ roots R ∧ (2:ℝ) • b ∉ roots R := by
  obtain ⟨e,d⟩ := he.metric (h.ne ha) (h.ne hb)
  exact ⟨by simpa using d,e,h.swap ha hb he,h.odd ha hb (Or.inl he.1),h.odd hb ha (Or.inl he.2)⟩

end System

end
end PolarHeat.Dynkin
