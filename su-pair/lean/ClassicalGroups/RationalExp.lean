/-
One-sided bounds on exponentials via sixteen steps of a positive Taylor polynomial.
-/
import ClassicalGroups.RationalGrid

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section




namespace RatPoint

def numerator (x d : ℤ) : ℤ :=
  120*d^5+x*(120*d^4+x*(60*d^3+x*(20*d^2+x*(5*d+x))))

def expStep (x : RatPoint) : RatPoint :=
  ⟨numerator x.num (16*x.den),120*(16*x.den)^5-1⟩

def low (x : RatPoint) := expStep x ^ 16
def high (x : RatPoint) := low (14-x) * (frac 10000 27183)^14

theorem real_step (x : RatPoint) :
    (expStep x).value = ∑ i ∈ range 6, (x.value/16)^i / (i.factorial:ℝ) := by
  have hh := x.positive
  have hh' := x.den_pos
  change (numerator x.num (16*x.den):ℝ) / ↑(120*(16*x.den)^5-1+1:ℕ) = _
  rw [Nat.sub_add_cancel (show 0 < 120*(16*x.den)^5 by positivity)]
  norm_num [numerator,value,sum_range_succ,Nat.factorial]
  field_simp;ring

theorem low_le (x : RatPoint) (hx : 0 ≤ x.value) : (low x).value ≤ exp x.value := by
  have he : exp x.value = exp (x.value/16)^16 := by
    rw [← exp_nat_mul];norm_num;ring
  rw [low,value_pow,real_step,he]
  exact pow_le_pow_left₀ (sum_nonneg fun i _ => by positivity)
    (sum_le_exp_of_nonneg (by positivity) _) _

theorem high_le (x : RatPoint) (hx : x.value ≤ 14) : (high x).value ≤ exp (-x.value) := by
  have hp : (frac 10000 27183).value ≤ exp (-1) := by
    rw [value_frac (by decide),exp_neg,le_inv_comm₀ (by positivity) (exp_pos _)]
    norm_num
    linarith [exp_one_lt_d9]
  have hh := low_le (14-x) (by rw [value_sub,value_lit];norm_num;linarith)
  rw [value_sub,value_lit] at hh
  rw [high,value_mul,value_pow]
  refine (mul_le_mul hh (pow_le_pow_left₀ ?_ hp _) ?_ (exp_pos _).le).trans_eq ?_
  · rw [value_frac (by decide)];positivity
  · positivity
  rw [← exp_nat_mul,← exp_add]
  norm_num;ring

theorem q_of_low {x q : RatPoint} {z : ℝ} (hx : 0 ≤ x.value) (hz : x.value ≤ z)
    (h : (1:RatPoint).le (q*low x) = true) : exp (-z) ≤ q.value := by
  rw [le_true,value_mul,value_lit,Nat.cast_one] at h
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have hp : 0 < (low x).value := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [low,value_pow];positivity
    intro e
    rw [← e,mul_zero] at h
    linarith
  exact h.trans (mul_le_mul_of_nonneg_left ((low_le x hx).trans (exp_le_exp.mpr hz))
    (nonneg_of_mul_nonneg_left (zero_le_one.trans h) hp))

end RatPoint
end
end HeatKernel.FirstFoot.Ensemble
