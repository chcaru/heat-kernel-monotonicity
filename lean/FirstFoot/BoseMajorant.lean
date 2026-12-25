/-
Each row of the divisor sum embeds in a geometric tail.
The estimate is on the difference of the two sums.
-/
import FirstFoot.GapPressure

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pressure

variable {x y : ℝ}

def major (x : ℝ) (k : ℕ) := exp (-x)^(k+1)/(1-exp (-x))

theorem series (hx : 0 < x) :
    HasSum (fun k : ℕ => exp (-x)^(k+1)) (bose x) := by
  rw [bose_exp hx,div_eq_mul_inv]
  refine ((hasSum_geometric_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hx))).mul_left (exp (-x))).congr_fun fun k => ?_
  rw [pow_succ']

theorem major_row (hx : 0 < x) (k : ℕ) :
    HasSum (fun j : ℕ => exp (-x)^(k+1+j)) (major x k) := by
  rw [major,div_eq_mul_inv]
  refine ((hasSum_geometric_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hx))).mul_left (exp (-x)^(k+1))).congr_fun fun j => ?_
  rw [pow_add]

theorem major_total (hx : 0 < x) : HasSum (major x) (pressure x) := by
  have hs := (series hx).div_const (1-exp (-x))
  rw [bose_exp hx, div_div] at hs
  rw [exp_form hx,sq]
  exact hs

theorem multiple (hx : 0 < x) (k : ℕ) :
    HasSum (fun j : ℕ => exp (-x) ^ ((k+1)*(j+1)))
      (bose (((k:ℝ)+1)*x)) := by
  have h := series (show 0 < ((k:ℝ)+1)*x by positivity)
  refine h.congr_fun fun j => ?_
  rw [pow_mul, ← exp_nat_mul]
  push_cast
  rw [mul_neg]

theorem major_difference (hx : 0 < x) (hxy : x ≤ y) (k : ℕ) :
    bose (((k:ℝ)+1)*x) - bose (((k:ℝ)+1)*y) ≤ major x k-major y k := by
  have hy := hx.trans_le hxy
  have hr := (major_row hx k).sub (major_row hy k)
  have hl := (multiple hx k).sub (multiple hy k)
  rw [← hl.tsum_eq, ← hr.tsum_eq]
  refine hl.summable.tsum_le_tsum_of_inj (fun j => (k+1)*j) ?_ ?_ ?_ hr.summable
  · exact fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h
  · intro i _
    exact sub_nonneg.mpr (pow_le_pow_left₀ (exp_pos _).le
      (exp_le_exp.mpr (neg_le_neg hxy)) _)
  · intro j
    rw [Nat.mul_succ, Nat.add_comm (k+1) ((k+1)*j)]

end Pressure

end
end HeatKernel.FirstFoot
