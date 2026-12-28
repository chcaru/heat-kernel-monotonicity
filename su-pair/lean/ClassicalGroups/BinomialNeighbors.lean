/-
A binomial peak bound from the two adjacent terms. This replaces the factorial asymptotic in the paper.
-/
import ClassicalGroups.WideConclusion

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}


def binTerm (n : ℕ) (x : ℝ) (r : ℕ) := x^r*(1-x)^(n-r)*(n.choose r:ℝ)

theorem next_term (hr : r < n) (x : ℝ) :
    binTerm n x (r+1)*((r:ℝ)+1)*(1-x) = binTerm n x r*((n:ℝ)-r)*x := by
  have h := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq n r)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hr.le,Nat.cast_succ] at h
  unfold binTerm
  rw [show n-r = n-(r+1)+1 by omega,pow_succ,pow_succ (1-x)]
  linear_combination x^r*x*(1-x)^(n-(r+1))*(1-x) * h

theorem bin_nn (hx : x ∈ Set.Icc (0:ℝ) 1) (n r : ℕ) : 0 ≤ binTerm n x r := by
  have := hx.1
  have := sub_nonneg.mpr hx.2
  unfold binTerm;positivity

theorem bin_right (hr : 0 < r) (hn : r < n) (hx : (n:ℝ)*x = r) (hp : x ∈ Set.Ioo (0:ℝ) 1) :
    binTerm n x r ≤ 2*binTerm n x (r+1) := by
  have hi : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he := next_term hn x
  have hg : ((n:ℝ)-r)*x = (r:ℝ)*(1-x) := by linarith
  rw [mul_assoc (binTerm n x r),hg,← mul_assoc] at he
  rw [mul_left_inj' (sub_pos.mpr hp.2).ne'] at he
  apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ) by positivity)
  linarith only [he,mul_le_mul_of_nonneg_left hi
    (bin_nn (Set.Ioo_subset_Icc_self hp) n (r+1))]

theorem bin_left (hr : 0 < r) (hn : r < n) (hx : (n:ℝ)*x = r) (hp : x ∈ Set.Ioo (0:ℝ) 1) :
    binTerm n x r ≤ 2*binTerm n x (r-1) := by
  have hi : (r:ℝ)+1 ≤ n := by exact_mod_cast hn
  have he := next_term (show r-1 < n by omega) x
  rw [Nat.sub_add_cancel hr,Nat.cast_sub hr,Nat.cast_one,sub_add_cancel] at he
  have hg : (r:ℝ)*(1-x) = ((n:ℝ)-r)*x := by linarith
  rw [mul_assoc (binTerm n x r),hg,← mul_assoc,mul_left_inj' hp.1.ne'] at he
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)-r by linarith)
  linarith only [he,mul_le_mul_of_nonneg_left hi
    (bin_nn (Set.Ioo_subset_Icc_self hp) n (r-1))]


theorem bin_peak (hr : 0 < r) (hn : r < n) (hx : (n:ℝ)*x = r) (hp : x ∈ Set.Ioo (0:ℝ) 1) :
    binTerm n x r ≤ 1/2 := by
  have hh : ∑ k ∈ range (n+1), binTerm n x k = 1 := by
    unfold binTerm;rw [← add_pow,add_sub_cancel,one_pow]
  have hs : ({r-1,r,r+1}:Finset ℕ) ⊆ range (n+1) := by
    intro k hk;simp at hk ⊢;omega
  have he := (sum_le_sum_of_subset_of_nonneg hs
    (fun k _ _ => bin_nn (Set.Ioo_subset_Icc_self hp) n k)).trans_eq hh
  rw [sum_insert (by simp;omega),sum_insert (by simp),sum_singleton] at he
  linarith only [he,bin_left hr hn hx hp,bin_right hr hn hx hp]

theorem left_choose (k : Fin n) : D (left k) = (n.choose k.val:ℝ) := by
  have he : ∏ i ∈ range k.val, ((n:ℝ)-i) = n.descFactorial k.val := by
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    exact prod_congr rfl fun i hi => (Nat.cast_sub ((mem_range.mp hi).trans k.isLt).le).symm
  rw [left_formula,prod_div_distrib,first_divisor,he,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem col_choose (k : Fin n) : D (col k) = (n.choose (hgt k):ℝ) := by
  by_cases h : lower k
  · rw [col,if_pos h,hgt,min_eq_left h,left_choose]
  obtain ⟨j,hj,hk⟩ := dual_col k h
  rw [col,if_neg h,hk,dual_D,hgt,min_eq_right (le_of_not_ge h),← hj,left_choose]
end
end HeatKernel.FirstFoot.LateTime
