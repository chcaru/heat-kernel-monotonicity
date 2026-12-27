/-
Each coordinate belongs to exactly n−1 pairs in the sine denominator.
-/
import FirstFoot.LatParity

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ}

def pairs (p : Vec n) :=
  ∏ i, ∏ j, if i < j then p i * p j else 1

theorem pairs_succ (p : Vec (n+1)) :
    pairs p = (∏ i : Fin n, p 0 * p i.succ) * pairs (p ∘ Fin.succ) := by
  rw [pairs,pairs,Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]
    simp
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_succ]
  simp [Fin.succ_lt_succ_iff]

theorem pairs_prod (p : Vec n) :
    pairs p = (∏ i, p i)^(n-1) := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    rw [pairs_succ,ih,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      Fin.prod_univ_succ p,Nat.add_sub_cancel,mul_pow]
    cases n with
    | zero => simp
    | succ n => simp only [Function.comp_apply,Nat.add_sub_cancel,pow_succ]; ring

theorem sine_move (u : Vec n) (w : Fin n → ℤ) :
    sine (move u w) = ((-1:ℝ)^(∑ i, w i))^(n-1) * sine u := by
  rw [← sign_product,← pairs_prod,sine,sine,pairs,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [moved,factor_add,sign_pair]
  split <;> simp

theorem normal_move (u : Vec n) (w : Fin n → ℤ) (hw : ∑ i, w i = 0) :
    normal (move u w) = normal u := by
  simp only [normal,factors,orders_move,sine_move,hw,zpow_zero,one_pow,one_mul]

end Lattice

end
end HeatKernel.FirstFoot
