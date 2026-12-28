/-
Tall columns are absorbed by a fixed geometric series at large scaled time.
-/
import ClassicalGroups.DiagramSplit

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


variable {u : ℝ}

theorem thin_pay (hn : 0 < n) (k : Fin n) (hk : thin u k) :
    (u-1)*hgt k ≤ (u/n)*cost k := by
  rw [price]
  unfold thin at hk
  field_simp
  linarith [mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ hgt k)]

theorem thick_pay (hu : 128 ≤ u) (k : Fin n) (hk : ¬thin u k) :
    D (col k)^2 * exp (-(u/n)*cost k) ≤ exp (-16) := by
  have hn := Fin.pos k
  have hn' : (0:ℝ) < n := by positivity
  have hu' : 0 < u := by linarith
  have he : u ≤ exp (u/8) := by
    have h := pow_div_factorial_le_exp (u/8) (by positivity) 2
    norm_num at h;nlinarith
  have hh : (n:ℝ) < u*hgt k := lt_of_not_ge hk
  have hd : (1:ℝ) ≤ hgt k := by
    have hh' : 0 < (hgt k:ℝ) := pos_of_mul_pos_right (hn'.trans hh) hu'.le
    have ht : 0 < hgt k := by exact_mod_cast hh'
    exact_mod_cast ht
  have hr : (n:ℝ)*exp (-(u/8)) ≤ hgt k := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ hgt k)]
  have hc : D (col k) ≤ exp ((hgt k:ℝ)*(u/8) + hgt k) := by
    refine (col_upper k).trans ?_
    rw [exp_add,exp_nat_mul]
    have h := pow_div_factorial_le_exp ((n:ℝ)*exp (-(u/8))) (by positivity) (hgt k)
    rw [mul_pow,exp_neg,inv_pow] at h
    rw [exp_neg] at hr
    have hh' := h.trans (exp_le_exp.mpr hr)
    rw [mul_comm (exp _ ^ _),← div_le_iff₀ (by positivity)]
    convert hh' using 1;ring
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nonneg_D _) hc 2) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_ofNat]
  have ht : u*(hgt k:ℝ)/2 ≤ u/n*cost k := by
    field_simp
    linarith [half k]
  linarith [mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ hgt k)]


theorem thin_all (hn : 0 < n) (g : Counts n) (h : ∀ k, ¬thin u k → g k = 0) :
    exp (-(u/n)*charge g) ≤ exp (-(u-1))^boxes g := by
  rw [← exp_nat_mul,exp_le_exp,neg_mul,mul_neg,neg_le_neg_iff,boxes,charge,Nat.cast_sum,
    sum_mul,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [Nat.cast_mul]
  by_cases hk : thin u k
  · linarith only [mul_le_mul_of_nonneg_left (thin_pay hn k hk) (by positivity : (0:ℝ) ≤ g k)]
  simp [h k hk]

def tails (g : Counts n) := ∏ k, exp (-16)^g k

theorem thick_all (hn : 0 < n) (hu : 128 ≤ u) (g : Counts n) (h : ∀ k, thin u k → g k = 0) :
    D (draw g)^2 * exp (-(u/n)*charge g) ≤ tails g := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nonneg_D _) (estimate hn g).2 2)
    (exp_pos _).le).trans ?_
  rw [charge,mul_sum,exp_sum,← prod_pow,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => by positivity) (fun k _ => ?_)
  by_cases hk : thin u k
  · simp [h k hk]
  have hc := pow_le_pow_left₀ (show (0:ℝ) ≤ D (col k)^2 * exp (-(u/n)*cost k) by positivity)
    (thick_pay hu k hk) (g k)
  rw [mul_pow,← exp_nat_mul,← pow_mul,mul_comm (2:ℕ),pow_mul,mul_left_comm (g k:ℝ)] at hc
  exact hc
end
end HeatKernel.FirstFoot.LateTime
