/-
Global comparison with the two half shifts and a strict quadratic correction in sin².
-/
import ClassicalGroups.ShiftProduct

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


theorem log_upper {q : ℝ} (h : 0 ≤ q) (hq : q < 1) :
    log (1-q) + q ≤ -(q^2/4) := by
  have hp := sub_pos.mpr hq
  have hs := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [log_sqrt hp.le] at hs
  have he : q/2 ≤ 1 - √(1-q) := by nlinarith [sq_sqrt hp.le,sq_nonneg (1-√(1-q))]
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ q/2) he 2,sq_sqrt hp.le]

theorem log_lower {w u : ℝ} (hw : w ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) (1/2)) :
    -(w*(u+2*u^2)) ≤ log (1-w*u) := by
  have he : w*u ≤ 1/2 := (mul_le_of_le_one_left hu.1 hw.2.le).trans hu.2
  have hp : 0 < 1-w*u := by linarith
  have hs := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hs
  have hf : (1-w*u)⁻¹ ≤ 1+w*(u+2*u^2) := by
    rw [inv_eq_one_div,div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right he (mul_nonneg hw.1.le (sq_nonneg u)),
      mul_le_mul_of_nonneg_right (show w^2 ≤ w by nlinarith [hw.1,hw.2]) (sq_nonneg u)]
  linarith

variable (F : Factors n t)
include F

theorem Factors.even (s x : ℝ) (he : P s = P x) : L n t s = L n t x := by
  have h := F.limit s
  rw [he] at h
  linarith [tendsto_nhds_unique h (F.limit x)]

theorem Factors.compare (x s : ℝ) (he : P (x+s) = 1-P x) (hs : P s = 1) :
    L n t 0 + L n t s ≤ L n t x + L n t (x+s) := by
  have he' : L n t s - L n t 0 ≤ (L n t x - L n t 0) + (L n t (x+s)-L n t 0) := by
    refine le_of_tendsto_of_tendsto (F.limit s) ((F.limit x).add (F.limit (x+s))) ?_
    filter_upwards with k
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hw := F.in_range i
    rw [← log_mul (unit_pos hw _).ne' (unit_pos hw _).ne']
    apply log_le_log (unit_pos hw _)
    rw [he,hs]
    nlinarith only [mul_nonneg (sq_nonneg (F.w i)) (mul_nonneg
      (P_range x).1 (sub_nonneg.mpr (P_range x).2))]
  linarith

def Factors.total (F : Factors n t) := ∑' i, F.w i

theorem Factors.total_pos : 0 < F.total :=
  F.sum.tsum_pos (i := 0) (fun i => (F.in_range i).1.le) (F.in_range 0).1


theorem Factors.lower (x : ℝ) (hx : P x ≤ 1/2) :
    L n t 0 - F.total*(P x + 2*P x^2) ≤ L n t x := by
  rw [sub_le_comm,← neg_le_neg_iff,neg_sub]
  refine le_of_tendsto_of_tendsto (F.sum.hasSum.tendsto_sum_nat.mul_const _).neg
    (F.limit x) ?_
  filter_upwards with k
  rw [sum_mul,← sum_neg_distrib]
  exact sum_le_sum fun i _ => log_lower (F.in_range i) ⟨(P_range x).1,hx⟩

theorem Factors.upper (x : ℝ) :
    L n t x ≤ L n t 0 - F.total*P x - (F.w 0)^2/4 * P x^2 := by
  have hi : L n t x - L n t 0 + F.total * P x ≤ -((F.w 0*P x)^2/4) := by
    refine le_of_tendsto ((F.limit x).add (F.sum.hasSum.tendsto_sum_nat.mul_const _)) ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [sum_mul,← sum_add_distrib]
    have he (i : ℕ) := log_upper (mul_nonneg (F.in_range i).1.le (P_range x).1)
      (sub_pos.mp (unit_pos (F.in_range i) x))
    apply le_trans (sum_le_sum fun i _ => he i)
    rw [sum_neg_distrib,neg_le_neg_iff]
    exact single_le_sum (f := fun i => (F.w i * P x)^2/4) (fun i _ => by positivity)
      (mem_range.mpr hk)
  linarith
end
end HeatKernel.FirstFoot.Ensemble
