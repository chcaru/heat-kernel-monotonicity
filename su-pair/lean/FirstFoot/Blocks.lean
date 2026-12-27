/-
The finite comparison in Section 7 of su-mean.tex.
Intervals are half open. The two block families have centers (n-2)/2
and (n-1)/2. The second family is complementary to the blocks at -1/2.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
open Finset

namespace HeatKernel.FirstFoot

/-- Signed block sums on a period with the attached total mass. -/
structure BlockSigns (n : ℕ) (b : ℕ → ℝ) : Prop where
  total : ∑ k ∈ range n, b k = 0
  upper : ∀ i j : ℕ, i + j + 1 = n → i < j → 0 ≤ ∑ k ∈ Ico i j, b k
  lower : ∀ i j : ℕ, i + j = n → i < j → ∑ k ∈ Ico i j, b k ≤ 0

/-- The two comparisons of weights in (29). -/
structure WeightOrder (n : ℕ) (A : ℕ → ℝ) : Prop where
  first : ∀ i j : ℕ, i + j + 1 = n → i < j → A j ≤ A i
  second : ∀ i j : ℕ, i + j + 2 = n → i < j → A j ≤ A i

variable {n : ℕ} {b A : ℕ → ℝ}

/-- Alternately strip the last and first indices from a symmetric block.
The subtracted constant on the left keeps track of the two boundary terms. -/
theorem strip_bounds (hb : BlockSigns n b) (hA : WeightOrder n A)
    (i j : ℕ) (h : i + j = n) (hij : i < j) :
    A (j - 1) * (∑ k ∈ Ico i j, b k) ≤ ∑ k ∈ Ico i j, A k * b k := by
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    obtain _ | r := j
    · omega
    simp only [Nat.succ_sub_one]
    rw [sum_Ico_succ_top (show i ≤ r by omega),
        sum_Ico_succ_top (show i ≤ r by omega), mul_add]
    refine add_le_add ?_ le_rfl
    by_cases hr : i = r
    · subst r
      simp
    have hir : i < r := by omega
    have hfirst := mul_le_mul_of_nonneg_right (hA.first i r (by omega) hir)
      (hb.upper i r (by omega) hir)
    refine hfirst.trans ?_
    rw [sum_eq_sum_Ico_succ_bot hir, sum_eq_sum_Ico_succ_bot hir, mul_add]
    refine add_le_add le_rfl ?_
    by_cases hs : i + 1 = r
    · subst r
      simp
    have hin : i + 1 < r := by omega
    have hsecond := mul_le_mul_of_nonpos_right
      (hA.second i (r-1) (by omega) (by omega))
      (hb.lower (i+1) r (by omega) hin)
    exact hsecond.trans (ih r (by omega) (i+1) (by omega) hin)

/-- Equation (27) under (29), valid for periods of both parities. -/
theorem dot_nonneg (hb : BlockSigns n b) (hA : WeightOrder n A) :
    0 ≤ ∑ k ∈ range n, A k * b k := by
  by_cases hn : n = 0
  · simp [hn]
  have h := strip_bounds hb hA 0 n (by omega) (by omega)
  rwa [← range_eq_Ico, hb.total, mul_zero] at h

end HeatKernel.FirstFoot
