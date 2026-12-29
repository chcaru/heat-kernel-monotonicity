/-
Pythagorean and integer constraints on individual axes.
-/
import PolarHeat.IsolatedRoots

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

lemma integer_norm {n : ℤ} (h : n ≠ 0) : (1:ℝ) ≤ (n:ℝ) ^ 2 := by
  have he : 1 ≤ n ^ 2 := by
    have hp : 0 < n ^ 2 := sq_pos_of_ne_zero h
    omega
  exact_mod_cast he

lemma integer_floor {n : ℤ} : (n:ℝ) ≤ (n:ℝ)^2 := by
  have he : n ≤ n ^ 2 := by
    rcases le_or_gt n 0 with h|h
    · exact h.trans (sq_nonneg _)
    nlinarith [show 1 ≤ n by omega]
  exact_mod_cast he

lemma integer_next {n : ℤ} (h : n ≠ 1) : 2*(n:ℝ) ≤ (n:ℝ)^2 := by
  have he := integer_norm (sub_ne_zero.mpr h)
  push_cast at he
  nlinarith

namespace Periods

variable (p : Periods R L Q)
include p

lemma size (i : ι) : 0 < ‖axis R i‖ ^ 2 := by
  rw [p.length]
  exact inv_pos.mpr (p.pos_sq _)

lemma dot (i : ι) (z : V) : ⟪axis R i,z⟫ = ‖axis R i‖ ^ 2 * ⟪(R i).a,z⟫ := by
  rw [p.length,axis,real_inner_smul_left]

omit p in
lemma part_size (R : ι → Factor V) (i : ι) (z : V) :
    ‖part R z i‖ ^ 2 = ‖axis R i‖ ^ 2 * ⟪(R i).a,z⟫ ^ 2 := by
  rw [part,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]

lemma bound (i : ι) (hz : z ∈ L) : ⟪axis R i,z⟫ ≤ ‖part R z i‖ ^ 2 := by
  obtain ⟨n,hn⟩ := p.integral _ hz i
  rw [p.dot,part_size,hn]
  exact mul_le_mul_of_nonneg_left integer_floor (p.size i).le

lemma stronger (i : ι) (hz : z ∈ L) (h : ⟪(R i).a,z⟫ ≠ 1) :
    2 * ⟪axis R i,z⟫ ≤ ‖part R z i‖ ^ 2 := by
  obtain ⟨n,hn⟩ := p.integral _ hz i
  rw [p.dot,part_size,hn,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (integer_next (fun e => h (by rw [hn,e,Int.cast_one]))) (p.size i).le

lemma minimum (hz : z ∈ L) (h : touched R z i) :
    ‖axis R i‖ ^ 2 ≤ ‖part R z i‖ ^ 2 := by
  obtain ⟨n,hn⟩ := p.integral _ hz i
  rw [part_size,hn]
  exact le_mul_of_one_le_right (p.size i).le (integer_norm (fun e => h (by rw [hn,e,Int.cast_zero])))

lemma pair_bound (h : ⟪(R i).a,(R j).a⟫ = 0) (z : V) :
    ‖part R z i‖ ^ 2 + ‖part R z j‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have he := sq_nonneg ‖part R z i + part R z j - z‖
  rw [norm_sub_sq_real,norm_add_sq_real,inner_add_left,part_orthogonal h,
    p.perpendicular,p.perpendicular] at he
  linarith

end Periods
end
end PolarHeat.Deck
