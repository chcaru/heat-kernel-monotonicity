/-
The change in the confluent denominator on inserting the first turn.
-/
import FirstFoot.LatWrap

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ}

theorem orders_rest (a : ℝ) (u : Vec n) (i : Fin n) :
    orders (Fin.cons a u) i.succ = orders u i := by
  rw [orders,orders,Fin.sum_univ_succ]
  simp [Fin.succ_lt_succ_iff]

theorem orders_head (a : ℝ) (u : Vec n) (h : ∀ j, ¬ wall (a-u j)) :
    orders (Fin.cons a u) 0 = 0 := by
  rw [orders,Fin.sum_univ_succ]
  simp [h]

theorem sine_cons (a : ℝ) (u : Vec n) :
    sine (Fin.cons a u) = (∏ i, factor (a-u i))*sine u := by
  rw [sine,sine,Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]
    simp
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_succ]
  simp [Fin.succ_lt_succ_iff]

theorem normal_cons (a : ℝ) (u : Vec n) :
    normal (Fin.cons a u) =
      ((orders (Fin.cons a u) 0).factorial:ℝ) * (∏ i, factor (a-u i)) * normal u := by
  rw [normal,factors,Fin.prod_univ_succ,sine_cons,normal,factors]
  simp only [orders_rest]
  ring

theorem orders_const (a : ℝ) : orders (n := n) (fun _ => a) = consecutive n := by
  funext i
  have h : univ.filter (fun j : Fin n => i < j) = Ioi i := by ext; simp
  simp only [orders,sub_self,wall_zero,and_true,sum_boole,h,Fin.card_Ioi,Nat.cast_id]
  rfl

end Lattice

end
end HeatKernel.FirstFoot
