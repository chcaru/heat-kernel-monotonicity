/-
Changing a turn by an integer changes a sine leading term only by a sign.
-/
import FirstFoot.LatTest

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ}

def move (u : Vec n) (w : Fin n → ℤ) : Vec n := fun i => u i + w i

theorem wall_add (x : ℝ) (k : ℤ) : wall (x+k) ↔ wall x := by
  have he : (-1:ℝ)^k ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [wall,wall,mul_add,mul_comm π (k:ℝ),sin_add_int_mul_pi,mul_eq_zero]
  simp only [he,false_or]

theorem factor_add (x : ℝ) (k : ℤ) : factor (x+k) = (-1:ℝ)^k * factor x := by
  simp only [factor,wall_add,mul_add,mul_comm π (k:ℝ),sin_add_int_mul_pi,cos_add_int_mul_pi]
  split <;> ring

theorem moved (u : Vec n) (w : Fin n → ℤ) (i j : Fin n) :
    move u w i - move u w j = u i-u j + ((w i-w j:ℤ):ℝ) := by
  simp only [move,Int.cast_sub]
  ring

theorem orders_move (u : Vec n) (w : Fin n → ℤ) : orders (move u w) = orders u := by
  funext i
  simp only [orders,moved,wall_add]

theorem sign_pair (k l : ℤ) : (-1:ℝ)^(k-l) = (-1:ℝ)^k * (-1:ℝ)^l := by
  rw [sub_eq_add_neg,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),zpow_neg,
    ← inv_zpow,inv_neg,inv_one]

theorem sign_product (w : Fin n → ℤ) (s : Finset (Fin n)) :
    (∏ i ∈ s, (-1:ℝ)^w i) = (-1:ℝ)^(∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]

end Lattice

end
end HeatKernel.FirstFoot
