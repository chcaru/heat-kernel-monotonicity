/-
Uniform error propagation, including the cubic factor on the unbounded interval.
-/
import ClassicalGroups.AffineScore

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

structure Span (n : ℕ) (T : ℝ) : Prop where
  low : (5:ℝ) ≤ n
  high : (n:ℝ) ≤ 13
  time : (n:ℝ) ≤ T

namespace Span
variable (h : Span n T)
include h

theorem large : 5 ≤ T := h.low.trans h.time
theorem real : (0:ℝ) < n := by linarith [h.low]
theorem pos : 0 < T := by linarith [h.large]

theorem discounted {k : ℕ} (hk : k ≤ 3) :
    T^k * remSize n T ≤ 13^k/100000000000 := by
  have hn := h.real
  have hx : (0:ℝ) ≤ (T-n)/n := div_nonneg (sub_nonneg.mpr h.time) hn.le
  have hr : T ≤ n*exp ((T-n)/n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hn.le)
    field_simp
    linarith
  have hm : (k:ℝ) ≤ n := by
    have : (k:ℝ) ≤ 3 := by exact_mod_cast hk
    linarith [h.low]
  have he := mul_le_mul_of_nonneg_right hm hx
  rw [mul_div_cancel₀ _ hn.ne'] at he
  rw [remSize,← mul_assoc,mul_right_comm,← div_eq_mul_one_div,div_le_div_iff_of_pos_right
    (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.pos.le hr k) (exp_pos _).le).trans ?_
  rw [mul_pow,← exp_nat_mul,mul_assoc,← exp_add]
  exact (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith))).trans
    (pow_le_pow_left₀ hn.le h.high k)

theorem drift_bounds :
    |drift n (π^2) T| ≤ 20*T^2 ∧ |drift' n T| ≤ 9*T := by
  have ht := h.time
  have hl := h.large
  have hn := h.real
  have hs : (n:ℝ)^2 ≤ 13*T := by nlinarith [h.high]
  have hy : (n:ℝ)^2 ≤ T^2 := by nlinarith
  have hr := mul_le_mul_of_nonneg_left hs h.pos.le
  have hpi : π^2 ≤ 10 := by nlinarith [pi_lt_d2,pi_pos]
  have hv : 0 ≤ (n:ℝ)^2-1 := by nlinarith [h.low]
  have hm : (n:ℝ)*((n:ℝ)^2-1)*π^2 ≤ 13*T^2*10 :=
    mul_le_mul (mul_le_mul h.high (by linarith) hv (by norm_num))
      hpi (sq_nonneg _) (by positivity)
  have hx : 0 ≤ 1 - 1/(n:ℝ) := sub_nonneg.mpr (by rw [div_le_iff₀ hn];linarith [h.low])
  have hc : 1 - 1/(n:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  rw [drift,drift',abs_le,abs_le]
  have ht' := h.pos
  constructor
  · constructor <;> linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg T),
      mul_nonneg (mul_nonneg hn.le hv) (sq_nonneg π),mul_nonneg hv ht'.le,
      mul_nonneg hx (sq_nonneg T),sq_nonneg T]
  constructor <;> linarith [mul_le_mul_of_nonneg_right hc ht'.le,mul_nonneg hx ht'.le]

end Span
end
end HeatKernel.FirstFoot.CentralCheck
