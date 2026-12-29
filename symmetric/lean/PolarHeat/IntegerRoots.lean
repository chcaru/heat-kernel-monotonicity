/-
Integrality and the shortest-outside condition force all root values into {0, 1, −1}.
-/
import PolarHeat.RootBlocks
import Mathlib.Tactic.IntervalCases

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

def touched (R : ι → Factor V) (z : V) (i : ι) : Prop := ⟪(R i).a,z⟫ ≠ 0

def part (R : ι → Factor V) (z : V) (i : ι) :=
  ⟪(R i).a,z⟫ • axis R i

omit [Fintype ι] in
lemma touched.sign (h : touched R z i) (hc : CentralValues R z) :
    ⟪(R i).a,z⟫ = 1 ∨ ⟪(R i).a,z⟫ = -1 := (hc i).resolve_left h

omit [Fintype ι] in
lemma touched.value (h : touched R z i) (hc : CentralValues R z) :
    part R z i = axis R i ∨ part R z i = -axis R i := by
  rcases h.sign hc with e|e <;> simp [part,e]

namespace Periods

variable (p : Periods R L Q)
include p
omit [Fintype ι]

lemma pos_sq (i : ι) : 0 < ‖(R i).a‖ ^ 2 :=
  pow_pos (norm_pos_iff.mpr (p.nz _)) _

lemma eval (i : ι) : ⟪(R i).a,axis R i⟫ = 1 := by
  rw [axis,real_inner_smul_right,real_inner_self_eq_norm_sq,inv_mul_cancel₀ (p.pos_sq _).ne']

lemma length (i : ι) : ‖axis R i‖ ^ 2 = (‖(R i).a‖ ^ 2)⁻¹ := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [axis]
  rw [real_inner_smul_left,p.eval,mul_one]

lemma upper (h : Outside L H z) (hq : Q ≤ H) (i : ι) :
    ⟪(R i).a,z⟫ ≤ 1 := by
  have hh := h.bound (hq (p.coroot i))
  rw [real_inner_smul_right,real_inner_comm (axis R i) z,norm_smul,Real.norm_of_nonneg two_pos.le,
    mul_pow,p.length,axis,real_inner_smul_left] at hh
  apply le_of_mul_le_mul_left _ (inv_pos.mpr (p.pos_sq i))
  linarith

lemma central (h : Outside L H z) (hq : Q ≤ H) : CentralValues R z := by
  intro i
  obtain ⟨n,hn⟩ := p.integral _ h.mem i
  have hh := h.bound (H.neg_mem (hq (p.coroot i)))
  rw [inner_neg_right,real_inner_smul_right,real_inner_comm (axis R i) z,norm_neg,norm_smul,
    Real.norm_of_nonneg two_pos.le,mul_pow,p.length,axis,real_inner_smul_left] at hh
  have hb : (-1:ℝ) ≤ ⟪(R i).a,z⟫ := by
    apply le_of_mul_le_mul_left _ (inv_pos.mpr (p.pos_sq i))
    linarith
  have hu := p.upper h hq i
  rw [hn] at hu hb ⊢
  have hl : -1 ≤ n := by exact_mod_cast hb
  have hr : n ≤ 1 := by exact_mod_cast hu
  interval_cases n <;> norm_num

end Periods
end
end PolarHeat.Deck
