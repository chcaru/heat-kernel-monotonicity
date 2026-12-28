/-
Multilinearity of the packed determinant and its residue at each address.
-/
import ClassicalGroups.PolynomialEntries

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

namespace Plan
variable (p : Plan) {h : ℕ}

theorem matrix_eq (hH : p.m+h ≤ 16) (i j : Fin (p.m+1)) :
    tableMatrix p.width p.m h p.packed i j =
      ∑ k : Fin 11, slotEval (p.base:ZMod (2^p.width)) (height h j) i.val (shift k.val) *
        (p.radix:ZMod (2^p.width))^(charge p.M (shift k.val)) := by
  rw [tableMatrix,Matrix.of_apply,p.packed_eq]
  refine sum_congr rfl fun a _ => ?_
  rw [slot_eval _ ((height_le j).trans hH),polynomial,Int.cast_sum,offset,p.rad,Int.cast_pow,
    Nat.mul_comm _ (p.D+1),pow_mul]
  simp only [Int.cast_mul,Int.cast_pow,height,charge]

theorem expanded (hH : p.m+h ≤ 16) :
    (tableMatrix p.width p.m h p.packed).det =
      ∑ v : Spin p.m, (jetEval (p.base:ZMod (2^p.width)) v h).det *
        (p.radix:ZMod (2^p.width))^address p.M v := by
  rw [Matrix.det_apply]
  simp only [p.matrix_eq hH]
  simp only [Matrix.det_apply,jetEval,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sum,smul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,smul_mul_assoc]
  rfl

theorem modular (hH : p.m+h ≤ 16) (hc : p.correct = true) :
    (∑ x : Index p.m, coeff h x*p.base^degreeOf h x.2.2*p.radix^address p.M x.1) ≡
      ↑(p.value h) [ZMOD (2:ℤ)^p.width] := by
  rw [show (2:ℤ)^p.width = ↑(2^p.width:ℕ) by push_cast;rfl,← ZMod.intCast_eq_intCast_iff,
    value,Int.cast_natCast,evaluate_eq hc,p.expanded hH]
  simp only [Index,Fintype.sum_prod_type,jet_eval,Int.cast_sum,Int.cast_mul,Int.cast_pow,sum_mul]

theorem decoded (hH : p.m+h ≤ 16) (hc : p.correct = true) (hr : r ≤ p.R) :
    p.Residue r (p.value h) univ (coeff (m:=p.m) h) (fun x => degreeOf h x.2.2)
      (fun x => address p.M x.1) := by
  apply Int.ModEq.of_dvd _ (p.modular hH hc)
  rw [radix,← pow_mul,width,span]
  apply pow_dvd_pow
  rw [mul_assoc,mul_comm (p.D+1)]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  have := Nat.mul_le_mul_left p.M hr
  omega

end Plan
end
end HeatKernel.FirstFoot.CentralCheck
