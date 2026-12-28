/-
Explicit factorial budgets for the omitted shells.
-/
import ClassicalGroups.SixDeterminant

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

def sixSize (m : ℕ) := (m+1).factorial * 7^(m*(m+1)/2+4)
def coin (m R : ℕ) := ((40*(m+1)-63)*(R+1)-(120*(m+1)+3))/60
def reserves (m R : ℕ) :=
  decide (5 ≤ m+1) && decide (m+1 ≤ 13) && decide (3 ≤ R) &&
    decide (120*(m+1)+3 ≤ (40*(m+1)-63)*(R+1)) &&
    decide (sixSize m * 100000000000 * 1000^coin m R ≤ 2718^coin m R)

theorem allowed {R : ℕ} (hr : reserves m R = true) :
    5 ≤ m+1 ∧ m+1 ≤ 13 ∧ 3 ≤ R ∧
    (coin m R:ℝ) ≤ (2*((m:ℝ)+1)/3-1.05)*(R+1)-2*(m+1)-0.05 ∧
    (sixSize m:ℝ) * 100000000000 ≤ exp (coin m R) := by
  simp only [reserves,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := hr
  refine ⟨ha,hb,hc,?_,?_⟩
  · have hu := Nat.div_mul_le_self ((40*(m+1)-63)*(R+1)-(120*(m+1)+3)) 60
    have hv := (Nat.le_sub_iff_add_le hd).mp hu
    have hw : (coin m R:ℝ)*60+(120*(m+1)+3) ≤ ((40*(m+1)-63:ℕ):ℝ)*(R+1) := by
      exact_mod_cast hv
    rw [Nat.cast_sub (by omega)] at hw
    push_cast at hw
    linarith
  have hp : (2718:ℝ)/1000 ≤ exp 1 := by linarith [exp_one_gt_d9]
  rw [← mul_one (coin m R:ℝ),exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hp _)
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact_mod_cast he

def rate (T : ℝ) (R : ℕ) := T+0.05-(2*T/3-1.05)*(R+1)

theorem allowance {R : ℕ} (hr : reserves m R = true) (ht : (↑(m+1:ℕ):ℝ) ≤ T) :
    sixSize m * exp (rate T R) ≤ 1/100000000000 * exp (-T) := by
  obtain ⟨_,_,hc,hd,he⟩ := allowed hr
  have hc' : (3:ℝ) ≤ R := by exact_mod_cast hc
  push_cast at ht
  have hu : rate T R ≤ -T-coin m R := by
    unfold rate
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hc')]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) (by positivity)).trans ?_
  rw [exp_sub,← mul_div_assoc,div_le_iff₀ (exp_pos _)]
  linarith [mul_le_mul_of_nonneg_right he (exp_pos (-T)).le]
end
end HeatKernel.FirstFoot.CentralCheck
