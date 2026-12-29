/-
A weight of width at most one is the projection of a subset indicator.
-/
import PolarHeat.TypeACell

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


def vertex (e : Fin n → V) (s : Finset (Fin n)) := ∑ i ∈ s, e i

namespace Frame
variable (h : Frame r e)
include h

lemma entry (s : Finset (Fin n)) (i) :
    atIndex r e (vertex e s) i = (if i ∈ s then 1 else 0) - s.card/(n:ℝ) := by
  have ht : atIndex r e (vertex e s) i = ∑ j ∈ s, atIndex r e (e j) i := inner_sum _ _ _
  rw [ht]
  simp [h.gram,sum_sub_distrib,div_eq_mul_inv]

lemma all : vertex e univ = 0 := by
  apply h.vanishes
  intro i
  rw [h.entry]
  simp [h.size.ne']

lemma norm (s : Finset (Fin n)) :
    ‖vertex e s‖^2 = r * ((s.card:ℝ) * (1 - s.card/(n:ℝ))) := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs =>
    lhs
    unfold vertex
  rw [sum_inner]
  simp only [h.value,h.entry,← mul_sum]
  rw [sum_congr rfl (g := fun _ => 1 - s.card/(n:ℝ))
    (fun i hi => by rw [if_pos hi]),sum_const,nsmul_eq_mul]

lemma complement (s : Finset (Fin n)) : vertex e sᶜ = -vertex e s := by
  rw [eq_neg_iff_add_eq_zero,add_comm,vertex,vertex,sum_add_sum_compl]
  exact h.all

lemma subset_value (hz : z ∈ weights e) (hw : ∀ i j, ⟪root r e i j,z⟫ ≤ 1)
    (hn : z ≠ 0) : ∃ s : Finset (Fin n), 0 < s.card ∧ s.card < n ∧ z = vertex e s := by
  haveI : NeZero n := ⟨by have := h.rank;omega⟩
  obtain ⟨j,-,hj⟩ := exists_min_image univ (atIndex r e z) univ_nonempty
  let s := univ.filter fun i => atIndex r e z j < atIndex r e z i
  have he (i) : atIndex r e z i = (if i ∈ s then 1 else 0) + atIndex r e z j := by
    obtain ⟨a,ha⟩ := h.p_int hz i j
    have hb := hw i j
    rw [ha] at hb
    have hb' : a ≤ 1 := by exact_mod_cast hb
    rw [diff] at ha
    split
    next hi =>
      have ha' : (0:ℝ) < a := ha ▸ sub_pos.mpr (mem_filter.mp hi).2
      have ht : 0 < a := by exact_mod_cast ha'
      rw [show a = 1 by omega,Int.cast_one] at ha
      linarith
    next hi =>
      have ht : atIndex r e z i ≤ atIndex r e z j :=
        le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
      rw [zero_add]; exact ht.antisymm (hj i (mem_univ _))
  have hv : z = vertex e s := by
    conv_lhs => rw [← h.reconstruct z]
    rw [sum_congr rfl (g := fun i => ((if i ∈ s then (1:ℝ) else 0) + atIndex r e z j) • e i)
      (fun i _ => by rw [he i])]
    simp_rw [add_smul]
    rw [sum_add_distrib,← smul_sum,show ∑ i,e i = 0 from h.all,smul_zero,add_zero]
    simp [ite_smul,vertex]
  have hj' : j ∉ s := by simp [s]
  have hl : s.card < n := by
    simpa using card_lt_card (show s ⊂ univ from ⟨subset_univ _,fun e => hj' (e (mem_univ j))⟩)
  refine ⟨s,?_,hl,hv⟩
  exact Nat.pos_of_ne_zero fun h0 => hn (by rw [hv,vertex,card_eq_zero.mp h0,sum_empty])

end Frame
end
end PolarHeat.TypeA
