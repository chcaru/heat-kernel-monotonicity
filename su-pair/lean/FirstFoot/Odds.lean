/-
After removing the single monomial, the small parameters in the
canonical product decay geometrically on both tails.
-/
import FirstFoot.CircleSeries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open Circle

variable {n : ℕ} {T : ℝ} {X : ℤ → ℝ}

/-- The odds in the linear factors. Labels ≤ 0 correspond to negative exponents. -/
def odds (X : ℤ → ℝ) (c : ℝ) (i : ℤ) :=
  if i ≤ 0 then exp (X i-c) else exp (c-X i)

theorem odds_pos (X : ℤ → ℝ) (c : ℝ) (i : ℤ) : 0 < odds X c i := by
  unfold odds
  split <;> exact exp_pos _

theorem OrderedLift.degree_pos (hr : OrderedLift n T X) (ht : 0 < T) : 0 < n := by
  by_contra! hn
  have h := hr.shift 0
  rw [show n = 0 by omega,Nat.cast_zero,add_zero] at h
  linarith

theorem OrderedLift.summable_line (hr : OrderedLift n T X) (ht : 0 < T) {q : ℝ}
    (hc : Valid q) (x : ℝ) : Summable fun i : ℤ => k q (X i-x) := by
  letI : NeZero n := ⟨(hr.degree_pos ht).ne'⟩
  let e : Fin n × ℤ ≃ ℤ := (Equiv.prodComm (Fin n) ℤ).trans (Int.divModEquiv n).symm
  rw [← e.summable_iff]
  refine (summable_prod_of_nonneg (fun _ => (hc.pos _).le)).mpr
    ⟨fun i => ?_,(hasSum_fintype _).summable⟩
  refine (hc.series ht (X (i:ℕ)-x)).congr fun j => ?_
  change k q _ = k q (X (j*n+↑(i:ℕ))-x)
  rw [add_comm (j*(n:ℤ)),hr.shift_int]
  congr 1
  ring

private theorem exp_bound {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ k 0 x := by
  rw [exp_neg, ← one_div,k,add_zero]
  apply one_div_le_one_div_of_le (cosh_pos _)
  rw [cosh_eq]
  linarith only [exp_le_exp.mpr (show -x ≤ x by linarith)]

theorem OrderedLift.summable_odds (hr : OrderedLift n T X) (ht : 0 < T) (c : ℝ) :
    Summable (odds X c) := by
  refine Summable.of_nonneg_of_le (fun i => (odds_pos _ _ i).le) ?_
    ((hr.summable_line ht at_zero (X 0)).mul_left (exp |c-X 0|))
  intro i
  unfold odds
  split
  next hi =>
    have h := exp_bound (sub_nonneg.mpr (hr.strict.monotone hi))
    rw [neg_sub,← k_neg 0 (X 0-X i),neg_sub] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [neg_le_abs (c-X 0)]
  next hi =>
    have h := exp_bound (sub_nonneg.mpr (hr.strict.monotone (le_of_not_ge hi)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [le_abs_self (c-X 0)]

end
end HeatKernel.FirstFoot
