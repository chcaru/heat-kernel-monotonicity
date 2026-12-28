/-
A bound on the full tensor-degree exponential moment by two Cauchy sums and the tall-column debt.
-/
import ClassicalGroups.DebtSum

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}


def chargeRate (n : ℕ) := exp (-(cutoff n-2))
def charged (g : Counts n) := D (draw g)^2 * exp ((boxes g:ℝ) - cutoff n/n*charge g)

theorem charged_nn (g : Counts n) : 0 ≤ charged g := by unfold charged;positivity

theorem boxes_add (f g : Counts n) : boxes (f+g) = boxes f+boxes g := by
  simp [boxes,add_mul,sum_add_distrib]

theorem charged_mul (f g : Counts n) : charged (f+g) ≤ charged f * charged g := by
  have h : charged (f+g) = exp (boxes (f+g):ℝ)*ticket (cutoff n) (f+g) := by
    rw [charged,ticket,mul_left_comm,← exp_add,neg_mul,sub_eq_add_neg]
  rw [h,boxes_add,Nat.cast_add,exp_add]
  apply (mul_le_mul_of_nonneg_left (combine (cutoff n) f g) (by positivity)).trans_eq
  rw [charged,charged,ticket,ticket,exp_sub,exp_sub,neg_mul,neg_mul,exp_neg,exp_neg]
  ring

theorem thick_charged (hn : 49 ≤ n) (g : Counts n) (h : ∀ k, thin (cutoff n) k → g k = 0) :
    charged g ≤ multipleDebt g := by
  rw [charged,multipleDebt]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nonneg_D _) (estimate (by omega) g).2 2)
    (exp_pos _).le).trans ?_
  rw [charge,boxes,Nat.cast_sum,mul_sum,← sum_sub_distrib,exp_sum,← prod_pow,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => by positivity) (fun k _ => ?_)
  by_cases hk : thin (cutoff n) k
  · simp [h k hk]
  have he := pow_le_pow_left₀ (by positivity) (thick_bound hn k hk) (g k)
  rw [mul_pow,← exp_nat_mul,← pow_mul,mul_comm (2:ℕ),pow_mul] at he
  convert he using 1
  push_cast;ring_nf

theorem thin_charged (hn : 0 < n) (g : Counts n) (h : ∀ k, ¬thin (cutoff n) k → g k = 0) :
    charged g ≤ chargeRate n^boxes g*D (draw g)^2 := by
  have he := thin_all hn g h
  rw [← exp_nat_mul] at he
  rw [charged,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [chargeRate,← exp_nat_mul,exp_le_exp]
  rw [exp_le_exp] at he
  linarith only [he]

theorem charges (hn : 49 ≤ n) (g : Counts n) :
    charged g ≤ (activity (chargeRate n) (firstPart (cutoff n) g) *
      activity (chargeRate n) (secondPart (cutoff n) g)) * multipleDebt (tall (cutoff n) g) := by
  rw [top_weight,bottom_weight]
  have hf := thin_charged (by omega : 0 < n) (top (cutoff n) g) (fun k hk => by simp [top,hk])
  have hb := thin_charged (by omega : 0 < n) (bottom (cutoff n) g) (fun k hk => by simp [bottom,hk])
  have hh := thick_charged hn (tall (cutoff n) g) (fun k hk => by simp [tall,hk])
  conv_lhs => rw [← split (cutoff n) g]
  exact (charged_mul _ _).trans (mul_le_mul
    ((charged_mul _ _).trans (mul_le_mul hf hb (charged_nn _) (hf.trans' (charged_nn _))))
    hh (charged_nn _) (by unfold chargeRate;positivity))
end
end HeatKernel.FirstFoot.LateTime
