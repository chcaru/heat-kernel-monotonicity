/-
The factorial and pi factors of a cluster of equal turns.
-/
import FirstFoot.LatCons

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ}

def constant : ℕ → ℝ
  | 0 => 1
  | n+1 => n.factorial * π^n * constant n

theorem constant_pos (n : ℕ) : 0 < constant n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    rw [constant]
    positivity

theorem normal_const (n : ℕ) (a : ℝ) :
    normal (n := n) (fun _ => a) = constant n := by
  induction n with
  | zero => simp [normal,factors,sine,constant]
  | succ n ih =>
    have he : (fun _ : Fin (n+1) => a) = Fin.cons a (fun _ : Fin n => a) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he,normal_cons,← he,orders_const,ih,constant]
    simp [factor_zero,consecutive]

theorem orders_fresh (a : ℝ) (u : Vec n) (h : ∀ j, ¬ wall (a-u j)) :
    orders (Fin.cons a u) = Fin.cons 0 (orders u) := by
  funext i
  cases i using Fin.cases <;> simp [orders_head a u h,orders_rest]

theorem normal_fresh (a : ℝ) (u : Vec n) (h : ∀ j, ¬ wall (a-u j)) :
    normal (Fin.cons a u) = (∏ i, sin (π*(a-u i)))*normal u := by
  rw [normal_cons,orders_head a u h]
  simp [factor,h]

end Lattice

end
end HeatKernel.FirstFoot
