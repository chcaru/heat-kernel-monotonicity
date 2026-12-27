/-
First reduce the turns modulo one. All lower jet orders needed for
column operations are then available, including at a translated wall.
-/
import FirstFoot.LatOnRay
import FirstFoot.LatPeriodic

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

theorem wall_fract (x y : ℝ) : wall (x-y) ↔ Int.fract x = Int.fract y := by
  rw [Int.fract_eq_fract,wall,sin_eq_zero_iff,mul_comm π]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,(mul_right_cancel₀ pi_pos.ne' h).symm⟩
  rintro ⟨k,h⟩
  exact ⟨k,by rw [h]⟩

def later (u : Vec n) (i : Fin n) :=
  univ.filter fun j => i < j ∧ Int.fract (u i) = Int.fract (u j)

theorem later_card (u : Vec n) (i : Fin n) : (later u i).card = orders u i := by
  simp only [later,orders,wall_fract,card_filter]

theorem next_order (u : Vec n) {i : Fin n} (h : 0 < orders u i) :
    ∃ j, Int.fract (u i) = Int.fract (u j) ∧ orders u j + 1 = orders u i := by
  rw [← later_card] at h
  obtain ⟨j,hj,hm⟩ := exists_min_image (later u i) id (card_pos.mp h)
  have hh : i < j ∧ Int.fract (u i) = Int.fract (u j) := (mem_filter.mp hj).2
  have he : later u j = (later u i).erase j := by
    ext k
    simp only [mem_erase,later,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hk,he⟩
      exact ⟨hk.ne',hh.1.trans hk,hh.2.trans he⟩
    rintro ⟨hn,hk,he⟩
    have hl : j ≤ k := hm k (mem_filter.mpr ⟨mem_univ k,hk,he⟩)
    exact ⟨lt_of_le_of_ne hl hn.symm,hh.2.symm.trans he⟩
  exact ⟨j,hh.2,by rw [← later_card,← later_card,he,card_erase_add_one hj]⟩

theorem complete (u : Vec n) : Complete (orders u) (fun j => Int.fract (u j)) := by
  have hh (d : ℕ) (i : Fin n) (hi : orders u i = d) (k : ℕ) (hk : k < d) :
      ∃ j, Int.fract (u j) = Int.fract (u i) ∧ orders u j = k := by
    induction d generalizing i with
    | zero => omega
    | succ d ih =>
      obtain ⟨j,he,hj⟩ := next_order u (i := i) (by omega)
      by_cases h : k = d
      · exact ⟨j,he.symm,by omega⟩
      obtain ⟨l,hl,hl'⟩ := ih j (by omega) (by omega)
      exact ⟨l,hl.trans he.symm,hl'⟩
  exact fun i k hk => hh _ i rfl k hk

def shift (w : Fin n → ℤ) (k : ℤ) : Fiber n k ≃ Fiber n (k + ∑ i, w i) where
  toFun v := ⟨fun i => v.val i + w i,by rw [sum_add_distrib,v.property]⟩
  invFun v := ⟨fun i => v.val i - w i,by rw [sum_sub_distrib,v.property,add_sub_cancel_right]⟩
  left_inv := by intro v; ext i; exact add_sub_cancel_right (v.val i) (w i)
  right_inv := by intro v; ext i; exact sub_add_cancel (v.val i) (w i)

theorem shift_level (r : Orders n) (u : Vec n) (w : Fin n → ℤ) (T : ℝ) (k : ℤ) :
    level r T (Lattice.recenter u w 0) (k + ∑ i, w i) = level r T u k := by
  rw [level,level,← (shift w k).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [lifted,shift,Equiv.coe_fn_mk,Int.cast_add,Lattice.recenter,add_zero]
  congr 1
  ext i j
  rw [Matrix.of_apply,Matrix.of_apply]
  congr 1
  ring

end
end HeatKernel.FirstFoot.Weyl
