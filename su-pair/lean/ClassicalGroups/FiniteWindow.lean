/-
An explicit short-time range. The inverse time T equals π²/t.
-/
import ClassicalGroups.CentralTransition

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}


structure Range (n : ℕ) (T : ℝ) : Prop where
  degree : 14 ≤ n
  rank : 6*n ≤ T

namespace Range
variable (w : Range n T)
include w

theorem real : (14:ℝ) ≤ n := by exact_mod_cast w.degree
theorem npos : 0 < n := by have := w.degree;omega
theorem nreal : (0:ℝ) < n := by linarith [w.real]
theorem size : 84 ≤ T := by linarith [w.rank,w.real]
theorem pos : 0 < T := by linarith [w.size]
theorem mono (h : T ≤ t) : Range n t := ⟨w.degree,w.rank.trans h⟩

theorem disk (hz : z ∈ Metric.ball (T:ℂ) 1) :
    ‖z‖ ≤ T+1 ∧ T-1 ≤ z.re ∧ T-1 ≤ ‖z‖ ∧ z ≠ 0 := by
  rw [Metric.mem_ball,dist_eq_norm] at hz
  have hu := norm_sub_norm_le z (T:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos w.pos] at hu
  have hh := Complex.re_le_norm ((T:ℂ)-z)
  rw [norm_sub_rev,Complex.sub_re,Complex.ofReal_re] at hh
  have hl := Complex.re_le_norm z
  exact ⟨by linarith,by linarith,by linarith,norm_pos_iff.mp (by linarith [w.size])⟩
end Range

theorem theta_le : theta ≤ exp 1 := by
  let u := fun k : ℤ => exp (-|(k:ℝ)|)
  have hg := hasSum_geometric_of_lt_one (exp_pos (-1)).le
    (exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0))
  have h : HasSum (fun k : ℕ => u k) ((1-exp (-1))⁻¹) :=
    hg.congr_fun fun k => by simp [u,← exp_nat_mul]
  have h' : HasSum (fun k : ℕ => u (-k)) ((1-exp (-1))⁻¹) := by simpa [u] using h
  refine le_trans (hasSum_le (fun k => ?_) one_gauss (HasSum.of_nat_of_neg h h')) ?_
  · simp only [u,exp_le_exp,neg_le_neg_iff]
    simpa using norm_square k
  have he : exp (-1) ≤ 2/5 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  have hf : (1-exp (-1))⁻¹ ≤ 5/3 := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
    linarith
  simp only [u,Int.cast_zero,abs_zero,neg_zero,exp_zero]
  linarith [exp_one_gt_d9]

theorem size_le (n : ℕ) : (n:ℝ) ≤ exp (n/16+2) := by
  have h : (16:ℝ) ≤ exp 3 := by
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (by linarith [exp_one_gt_d9] : (27:ℝ)/10 ≤ exp 1) 3
    rw [← exp_nat_mul] at h'
    norm_num at h'
    linarith
  rw [show (n:ℝ)/16+2 = ((n:ℝ)/16-1)+3 by ring,exp_add]
  linarith [mul_le_mul_of_nonneg_left h (exp_pos (n/16-1)).le,add_one_le_exp (n/16-1)]

theorem base_le : (13:ℝ) ≤ exp (26/10) := by
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤26/10) 7)
  norm_num [sum_range_succ,Nat.factorial]
end
end HeatKernel.FirstFoot.EarlyPeak
