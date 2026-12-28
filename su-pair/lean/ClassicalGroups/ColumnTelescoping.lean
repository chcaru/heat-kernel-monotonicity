/-
Telescoping the factors for a single column without a hook formula.
-/
import ClassicalGroups.SignedColumns

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


theorem telescope {i k N : ℕ} (hi : i < k) (hk : k ≤ N) :
    ∏ j ∈ range N, (if k ≤ j then 1 + 1/((j:ℝ)-i) else 1) =
      ((N:ℝ)-i)/(k-i) := by
  induction N, hk using Nat.le_induction with
  | base =>
    rw [prod_eq_one (fun j hj => if_neg (not_le.mpr (mem_range.mp hj))),
      div_self (sub_ne_zero.mpr (show (k:ℝ) ≠ i by exact_mod_cast hi.ne'))]
  | succ N h ih =>
    rw [prod_range_succ,ih,if_pos h,Nat.cast_succ]
    have he : (N:ℝ) ≠ i := by exact_mod_cast (hi.trans_le h).ne'
    have hh : (k:ℝ) ≠ i := by exact_mod_cast hi.ne'
    have h1 := sub_ne_zero.mpr he
    have h2 := sub_ne_zero.mpr hh
    field_simp;ring

theorem left_factor (k i : Fin n) :
    ∏ j ∈ Ioi i, factor (left k) i j =
      if i.val < k.val then ((n:ℝ)-i.val)/(k.val-i.val) else 1 := by
  by_cases h : i < k
  · rw [if_pos (show i.val < k.val from h),← telescope h k.isLt.le,
      ← Fin.prod_univ_eq_prod_range]
    have hv : Ioi i = univ.filter (fun j => i < j) := by ext;simp
    rw [hv,prod_filter]
    refine prod_congr rfl fun j _ => ?_
    simp only [factor,left,if_pos h]
    split_ifs <;> first | omega | (push_cast; ring)
  rw [if_neg (show ¬ i.val < k.val from h)]
  refine prod_eq_one fun j hj => ?_
  have he : ¬ j < k := fun e => h ((mem_Ioi.mp hj).trans e)
  simp [factor,left,h,he]

theorem left_formula (k : Fin n) :
    D (left k) = ∏ i ∈ range k.val, ((n:ℝ)-i)/(k.val-i) := by
  have hm : Monotone (left k) := by
    intro i j hij;unfold left;split_ifs <;> omega
  rw [normalized_D hm]
  simp_rw [left_factor]
  rw [Fin.prod_univ_eq_prod_range (fun i => if i<k.val then ((n:ℝ)-i)/(k.val-i) else 1),
    ← prod_filter]
  congr 1
  ext i
  simp;omega

theorem first_divisor (k : ℕ) :
    ∏ i ∈ range k, ((k:ℝ)-i) = (k.factorial:ℝ) := by
  rw [← prod_range_reflect (fun i => (k:ℝ)-i),Nat.factorial_eq_prod_range_add_one,
    Nat.cast_prod]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast;ring


theorem left_upper (k : Fin n) : D (left k) ≤ (n:ℝ)^k.val / ↑k.val.factorial := by
  rw [left_formula,prod_div_distrib,first_divisor]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (prod_le_prod (g := fun _ => (n:ℝ)) ?_ ?_) (by simp)
  · intro i hi
    exact sub_nonneg.mpr (by exact_mod_cast ((mem_range.mp hi).trans k.isLt).le)
  exact fun _ _ => sub_le_self _ (by positivity)

theorem col_upper (k : Fin n) : D (col k) ≤ (n:ℝ)^hgt k / ↑(hgt k).factorial := by
  by_cases h : lower k
  · rw [col,if_pos h,hgt,min_eq_left h]
    exact left_upper k
  obtain ⟨j,hj,hk⟩ := dual_col k h
  rw [col,if_neg h,hk,dual_D,hgt,min_eq_right (le_of_not_ge h),← hj]
  exact left_upper j
end
end HeatKernel.FirstFoot.LateTime
