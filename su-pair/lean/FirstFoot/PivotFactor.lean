/-
Closed forms for the determinant of the two changes of basis and the limiting products.
-/
import FirstFoot.PivotRows

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {m d j a b : ℕ} {t : ℝ}

theorem common_eq (d j : ℕ) (ht : 0 < t) :
    commonFactor d j t = ((2*t)^(j*j))⁻¹ := by
  rw [commonFactor,testCols_det,mul_one,basis_prod,Fin.prod_univ_succ]
  have he : basis d j t 0 0 = 1 := by simp [basis,changeRows]
  rw [he,one_mul]
  simp only [basis_diag d j ht]
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < j then ((2*t)^j)⁻¹ else (1:ℝ)),prod_ite,
    show {i ∈ range (d+j) | i < j} = range j by ext; simp; omega]
  simp [pow_mul]

def factorials (n : ℕ) := ∏ k ∈ range n, (k.factorial:ℝ)

theorem factorials_pos (n : ℕ) : 0 < factorials n :=
  prod_pos fun k _ => by exact_mod_cast Nat.factorial_pos k

theorem gain_zero (d j : ℕ) : gain (d+j) d 0 = (-1:ℝ)^j := by
  have he : wave (d+j) 1 = (-1:ℝ)^(d+j) := by simp [wave]
  rw [gain,exp_zero,one_mul,he,pow_add,mul_right_comm,← mul_pow]
  simp

theorem constant_eq (d j : ℕ) :
    constant d j = (-1:ℝ)^j * (factorials d * factorials j) := by
  unfold constant
  have he (i : Fin (d+j)) : consecutive (d+j+1) i.succ = d+j-1-i.val := by
    unfold consecutive
    simp
    omega
  simp only [he]
  rw [Fin.prod_univ_eq_prod_range (fun i => diagonal d j 0 (d+j-1-i)),
    prod_range_reflect (diagonal d j 0),prod_range_add]
  have hl : ∏ k ∈ range d, diagonal d j 0 k = factorials d :=
    prod_congr rfl fun _ hk => if_pos (mem_range.mp hk)
  rw [hl]
  simp only [diagonal,not_lt.mpr (Nat.le_add_right d _),if_false,add_tsub_cancel_left,
    gain_zero,prod_mul_distrib,prod_const,card_range,← pow_mul]
  have hh : (-1:ℝ)^(j*j) = (-1:ℝ)^j := by simp [neg_one_pow_eq_ite,Nat.even_mul]
  rw [hh]
  unfold factorials
  ring

end SliceLimit

end
end HeatKernel.FirstFoot
