/-
The trace-zero width test and explicit nearest lifts for type A.
-/
import PolarHeat.TypeAPeriod

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


namespace Frame
variable (h : Frame r e)
include h

lemma reconstruct (x : V) : (∑ i, atIndex r e x i • e i) = x := by
  apply h.coord_ext
  intro j
  change ⟪rescale r (e j),∑ i, atIndex r e x i • e i⟫ = _
  rw [inner_sum]
  have he (i) : ⟪rescale r (e j),atIndex r e x i • e i⟫ =
      atIndex r e x i * atIndex r e (e i) j := real_inner_smul_right ..
  simp [he,h.gram,mul_sub,sum_sub_distrib,← sum_mul,h.coord_sum]

lemma pairing (x z : V) : ⟪x,z⟫ = r * ∑ i, atIndex r e z i * atIndex r e x i := by
  conv_lhs =>
    rw [real_inner_comm,← h.reconstruct z,sum_inner]
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [real_inner_smul_left,h.value]; ring

lemma bounds (hx : ∀ i j, ⟪root r e i j,x⟫ ≤ 1) :
    ∃ c : ℝ, ∀ i, -1 ≤ 2*atIndex r e x i - c ∧ 2*atIndex r e x i - c ≤ 1 := by
  haveI : NeZero n := ⟨by have := h.rank; omega⟩
  obtain ⟨j,-,hj⟩ := exists_min_image univ (atIndex r e x) univ_nonempty
  refine ⟨2*atIndex r e x j + 1,fun i => ?_⟩
  have he := hx i j
  rw [diff] at he
  constructor <;> linarith [hj i (mem_univ _)]

lemma cell (hx : ∀ i j, ⟪root r e i j,x⟫ ≤ 1) : InCell (coroots e) x := by
  obtain ⟨c,hc⟩ := h.bounds hx
  apply cell_iff.mpr
  intro z hz
  have hb (i) : atIndex r e z i * (2*atIndex r e x i-c) ≤
      atIndex r e z i * atIndex r e z i := by
    obtain ⟨a,ha⟩ := h.q_int hz i
    rw [ha]
    rcases lt_trichotomy a 0 with h₁|h₁|h₁
    · have hi : (a:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h₁
      exact mul_le_mul_of_nonpos_left (hi.trans (hc i).1) (by linarith)
    · simp [h₁]
    have hi : (1:ℝ) ≤ a := by exact_mod_cast Int.add_one_le_of_lt h₁
    exact mul_le_mul_of_nonneg_left ((hc i).2.trans hi) (by linarith)
  have he := sum_le_sum (s := univ) fun i _ => hb i
  simp only [mul_sub,sum_sub_distrib,← sum_mul,h.coord_sum,zero_mul,sub_zero,
    mul_left_comm (atIndex r e z _) (2:ℝ),← mul_sum] at he
  rw [← real_inner_self_eq_norm_sq,h.pairing,h.pairing,mul_left_comm]
  exact mul_le_mul_of_nonneg_left he h.pos.le

end Frame
end
end PolarHeat.TypeA
