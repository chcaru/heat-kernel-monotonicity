/-
An explicit total mass for the tilted majorant before passing to the original spectral labels.
-/
import ClassicalGroups.TiltedCharges

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}


def grant (v : Record n) :=
  (1/(n.factorial:ℝ)) * ((activity (chargeRate n) v.2.1.1 *
    activity (chargeRate n) v.2.1.2)*multipleDebt v.2.2)

theorem grant_nn (v : Record n) : 0 ≤ grant v :=
  mul_nonneg (by positivity) (mul_nonneg
    (mul_nonneg (active (exp_pos _).le _) (active (exp_pos _).le _)) (multipleDebt_nn _))

def allowance (n : ℕ) :=
  ((1-chargeRate n)⁻¹^(n^2))^2 * ∏ i : Fin n, (1-debt i)⁻¹

theorem grant_sum (hn : 49 ≤ n) : HasSum (grant (n:=n)) (allowance n) := by
  have hp : 0 < n := by omega
  have hf := cauchy hp (show 0 ≤ chargeRate n from (exp_pos _).le)
    (exp_lt_one_iff.mpr (by linarith [(cutoff_bounds hn).1] : -(cutoff n-2) < 0))
  rw [one_div,← inv_pow] at hf
  have ha := cross_nonnegative hf hf (active (exp_pos _).le) (active (exp_pos _).le)
  have hm := cross_nonnegative ha (multipleDebt_sum n)
    (fun _ => mul_nonneg (active (exp_pos _).le _) (active (exp_pos _).le _)) multipleDebt_nn
  have hl : HasSum (fun _ : Equiv.Perm (Fin n) => 1/(n.factorial:ℝ)) 1 := by
    convert hasSum_fintype (fun _ : Equiv.Perm (Fin n) => 1/(n.factorial:ℝ)) using 1
    rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hh := cross_nonnegative hl hm (fun _ => by dsimp;positivity) (fun _ => mul_nonneg
    (mul_nonneg (active (exp_pos _).le _) (active (exp_pos _).le _)) (multipleDebt_nn _))
  rw [one_mul] at hh
  rw [allowance,sq];exact hh

theorem small_charge (hn : 0 < n) : n*chargeRate n ≤ 0.0822 := by
  rw [chargeRate,cutoff,show -(log (n:ℝ)+9/2-2) = -(2.5)-log n by ring,
    exp_sub,exp_log (by positivity),mul_div_cancel₀ _ (by positivity),exp_neg,
    inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have h := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2.5 by norm_num) 12
  norm_num [sum_range_succ,Nat.factorial] at h
  norm_num;linarith

theorem small_inverse (hx : 0 ≤ x) (hu : x ≤ 0.005) :
    (1-x)⁻¹ ≤ exp (1.01*x) := by
  refine le_trans ?_ (add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-x)]
  nlinarith

theorem allowance_le (hn : 49 ≤ n) : allowance n ≤ exp (n/6+2) := by
  have hi : (49:ℝ) ≤ n := by exact_mod_cast hn
  have he := small_charge (by omega : 0 < n)
  have hp : 0 ≤ chargeRate n := (exp_pos _).le
  have hh : chargeRate n ≤ 0.005 := by nlinarith
  have hg := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) (small_inverse hp hh) (n^2)
  rw [allowance,exp_add]
  apply mul_le_mul _ (total_limit hn)
  · apply prod_nonneg;intro i _
    exact inv_nonneg.mpr (sub_nonneg.mpr ((debt_small i).trans (by norm_num)))
  · positivity
  refine (pow_le_pow_left₀ (pow_nonneg (inv_nonneg.mpr (by linarith)) _) hg 2).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat,Nat.cast_pow]
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)]
end
end HeatKernel.FirstFoot.LateTime
