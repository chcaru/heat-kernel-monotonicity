/-
Two successive function rows. Retain the signs even at zeros of either minor.
-/
import FirstFoot.WrPlucker

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

variable {n : ℕ}

def spike (j : Fin n) : Vec n := fun k => if k = j then 1 else 0

def drop (p : Vec (n+2)) : Vec (n+1) := fun i => p ((0 : Fin (n+1)).succ.succAbove i)

theorem reduce (M : Table (n+1)) (i : Fin (n+1)) (hi : M i = spike i) :
    det M = det (fun j l => M (i.succAbove j) (i.succAbove l)) := by
  rw [det,Matrix.det_succ_row _ i,sum_eq_single i]
  · have he : (-1:ℝ)^((i:ℕ)+i) = 1 := by rw [← two_mul,pow_mul]; norm_num
    rw [he, Matrix.of_apply,hi,spike,if_pos rfl,one_mul,one_mul]
    rfl
  · intro j _ hj
    rw [Matrix.of_apply,hi,spike,if_neg hj,mul_zero,zero_mul]
  · simp

theorem first_reduce (B : Fin n → Vec (n+1)) : det (head (spike 0) B) = det (strip ∘ B) := by
  rw [reduce _ 0 (first _ _)]
  simp only [Fin.succAbove_zero,rest]
  rfl

theorem second_reduce (b : Vec (n+2)) (B : Fin n → Vec (n+2)) :
    det (head b (head (spike (0 : Fin (n+1)).succ) B)) =
      det (head (drop b) (drop ∘ B)) := by
  let i := (0 : Fin (n+1)).succ
  rw [reduce _ i (by rw [show i = (0 : Fin (n+1)).succ from rfl,rest,first])]
  congr 1
  funext j
  unfold i
  cases j using Fin.cases
  · simp only [Fin.succ_succAbove_zero,first]
    rfl
  · simp only [Fin.succ_succAbove_succ,Fin.succAbove_zero,rest]
    rfl

theorem jacobi (B : Fin n → Vec (n+2)) (b c : Vec (n+2)) :
    det (head (strip b) (strip ∘ B)) * det (head (drop c) (drop ∘ B)) -
      det (head (strip c) (strip ∘ B)) * det (head (drop b) (drop ∘ B)) =
      det (strip ∘ (strip ∘ B)) * det (head c (head b B)) := by
  have he := adjacent B (spike (0 : Fin (n+1)).succ) b c
  have hh : strip (spike (0 : Fin (n+1)).succ) = spike 0 := by
    funext j
    simp only [strip,spike,Fin.succ_inj]
  rw [hh,first_reduce,second_reduce,second_reduce] at he
  linear_combination -he

end Wronskians

end
end HeatKernel.FirstFoot
