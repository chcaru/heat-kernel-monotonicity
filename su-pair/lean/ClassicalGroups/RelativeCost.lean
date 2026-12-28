/-
A uniform budget for the normalized determinant and its derivatives, before division by the leading term.
-/
import ClassicalGroups.AbsoluteTail

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}


def small (n : ℕ) := (4/5:ℝ)^(n-1)/10000

theorem numerical (hn : 14 ≤ n) :
    (n:ℝ)^2 * (1/11:ℝ)^(n-3) * (243*(10/9)^n) ≤ small n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [small]
  | succ n h ih =>
    have hn : (14:ℝ) ≤ n := by exact_mod_cast h
    have h1 : ((n:ℝ)+1)^2 ≤ 2*(n:ℝ)^2 := by nlinarith
    rw [small,show n+1-3=n-3+1 by omega,show n+1-1=n-1+1 by omega,
      Nat.cast_succ,pow_succ (1/11:ℝ),pow_succ (10/9:ℝ),pow_succ (4/5:ℝ)]
    unfold small at ih
    linarith only [ih,mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1/11:ℝ)^(n-3)*(10/9)^n
      by positivity),show 0 ≤ (4/5:ℝ)^(n-1) by positivity]

theorem residual (w : Range n T) :
    exp (exponent T) * exp n ≤ 243*(10/9)^n := by
  have he : exp 5 ≤ 243 := by
    have h := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 5
    rw [← exp_nat_mul] at h;norm_num at h;exact h
  have hf : exp (1/10) ≤ 10/9 := by
    refine (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
    norm_num
  rw [← exp_add]
  refine le_trans ?_ (mul_le_mul he (pow_le_pow_left₀ (exp_pos _).le hf n)
    (by positivity) (by norm_num))
  rw [← exp_nat_mul,← exp_add,exp_le_exp,exponent]
  linarith [w.rank]

theorem small_error (w : Range n T) : T^2 * error n T ≤ small n := by
  have hp : 0 < T-1 := by linarith [w.size]
  let a := n/(2*(T-1))
  have ha : a ≤ 1/11 := by
    unfold a;rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [w.rank,w.real]
  have hb : T*a ≤ n := by
    unfold a;rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [w.size]
  have ht := w.pos
  have hc : 0 ≤ a := by unfold a;positivity
  rw [error,show n-1=2+(n-3) by have := w.degree;omega,pow_add,← mul_assoc (T^2),
    ← mul_assoc (T^2),← mul_pow]
  exact (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hb _)
    (pow_le_pow_left₀ hc ha _) (by positivity) (by positivity)) (residual w)
    (by positivity) (by positivity)).trans (numerical w.degree)

theorem small_pos (n : ℕ) : 0 < small n := by unfold small;positivity
theorem error_pos (w : Range n T) : 0 < error n T := by
  have := w.nreal
  have : 0 < T-1 := by linarith [w.size]
  unfold error;positivity

theorem error_le (w : Range n T) : error n T ≤ small n :=
  (le_mul_of_one_le_left (error_pos w).le (by nlinarith [w.size] : 1 ≤ T^2)).trans (small_error w)
end
end HeatKernel.FirstFoot.EarlyPeak
