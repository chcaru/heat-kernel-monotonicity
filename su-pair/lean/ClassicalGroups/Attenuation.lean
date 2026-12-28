/-
A global half-shift loss from the fourth derivative at zero.
-/
import ClassicalGroups.LogReinforcement

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def attenuation (n : ℕ) (t : ℝ) := -log (ratio n t)

theorem Factors.localized (F : Factors n t) (ht : 0 < t) (x : ℝ) (h : P x ≤ 0.01) :
    model (L n t 0) F.total (0.45*(attenuation n t-0.77*F.total)) x ≤ L n t x := by
  have hl := F.limit (1/2)
  simp only [P_half,mul_one] at hl
  have hs := F.sum.hasSum.tendsto_sum_nat
  have hh : -F.total*P x + (L n t (1/2)-L n t 0+0.77*F.total)*(0.45*P x^2) ≤
      L n t x - L n t 0 := by
    apply le_of_tendsto_of_tendsto ((hs.neg.mul_const _).add
      ((hl.add (hs.const_mul _)).mul_const _)) (F.limit x)
    filter_upwards with k
    simp only [← sum_neg_distrib,mul_sum,sum_mul,← sum_add_distrib]
    exact sum_le_sum fun i _ => one_bound (F.in_range i) ⟨(P_range _).1,h⟩
  rw [model,attenuation,ratio_log n ht]
  linarith only [hh]

theorem fourth_estimate (F : Factors n t) (ht : 0 < t) :
    F.total*(8*π^4)-0.45*(attenuation n t-0.77*F.total)*(24*π^4) ≤ J 4 (L n t) := by
  let a := L n t 0
  let b := F.total
  let c := 0.45*(attenuation n t-0.77*F.total)
  rw [← (model_jet a b c).2]
  apply compare (model_smooth _ _ _) (log_smooth _ ht) 4
  · intro i hi
    interval_cases i
    · simp [J,model,a,P_zero]
    · rw [odd_zero 1 (by decide) (even_L ht _),odd_zero 1 (by decide) (model_even _ _ _)]
    · exact (model_jet a b c).1.trans (total_jets F ht).symm
    · rw [odd_zero 3 (by decide) (even_L ht _),odd_zero 3 (by decide) (model_even _ _ _)]
  filter_upwards [P_smooth.continuous.continuousAt.eventually
    (gt_mem_nhds (show P 0 < 0.01 by norm_num [P_zero]))] with x hx
  exact F.localized ht x hx.le

theorem attenuation_le (n : ℕ) (ht : 0 < t) {x : ℝ} :
    x ≤ attenuation n t ↔ ratio n t ≤ exp (-x) := by
  rw [attenuation,← log_le_log_iff (ratio_pos n ht) (exp_pos _),log_exp]
  constructor <;> intro <;> linarith
end
end HeatKernel.FirstFoot.Ensemble
