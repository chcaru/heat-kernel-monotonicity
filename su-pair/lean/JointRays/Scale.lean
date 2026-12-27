/-
For positive orders a difference of two exponential moments
gives an explicit normalization on the entire positive axis.
-/
import JointRays.RealOrder

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

variable {β q : ℝ}

def window (q t : ℝ) := exp (-(q*t)) - exp (-((2*q)*t))

def multiplier (n : ℕ) (β : ℝ) :=
  (1 / CommonRay.gap n)^β - (1 / (2*CommonRay.gap n))^β

theorem multiplier_pos (hn : 2 ≤ n) (hβ : 0 < β) : 0 < multiplier n β := by
  have hp := gap_pos hn
  exact sub_pos.mpr (rpow_lt_rpow (by positivity)
    (one_div_lt_one_div_of_lt hp (by linarith)) hβ)

theorem window_positive (hq : 0 < q) (ht : 0 < t) :
    0 < window q t ∧ window q t ≤ q*t := by
  have hp := mul_pos hq ht
  have he := exp_pos (-(q*t))
  have hu : exp (-(q*t)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)
  rw [window,show -(2*q*t) = -(q*t) + -(q*t) by ring,exp_add]
  constructor
  · exact sub_pos.mpr (mul_lt_of_lt_one_right he (exp_lt_one_iff.mpr (neg_neg_of_pos hp)))
  have hh : 1-exp (-(q*t)) ≤ q*t := by linarith [Real.add_one_le_exp (-(q*t))]
  rw [show exp (-(q*t)) - exp (-(q*t)) * exp (-(q*t)) =
        exp (-(q*t)) * (1-exp (-(q*t))) by ring]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hu) hu).trans hh

theorem exponential_integral (hβ : 0 < β) (hq : 0 < q) :
    Integrable (fun t : ℝ => exp (-(q*t))) (powerLaw β) ∧
    (∫ t, exp (-(q*t)) ∂powerLaw β) = (1/q)^β * Gamma β := by
  have he := (weighted_integral β (fun t => exp (-(q*t)))).trans
    (Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hq)
  refine ⟨?_,he⟩
  by_contra hf
  rw [integral_undef hf] at he
  exact (mul_pos (rpow_pos_of_pos (one_div_pos.mpr hq) β) (Gamma_pos_of_pos hβ)).ne he

theorem scale_integral (hn : 2 ≤ n) (hβ : 0 < β) :
    Integrable (window (CommonRay.gap n)) (powerLaw β) ∧
    (∫ t, window (CommonRay.gap n) t ∂powerLaw β) = multiplier n β * Gamma β := by
  obtain ⟨hi,h₁⟩ := exponential_integral hβ (gap_pos hn)
  obtain ⟨hj,h₂⟩ := exponential_integral hβ (mul_pos two_pos (gap_pos hn))
  refine ⟨hi.sub hj,?_⟩
  unfold window multiplier
  rw [integral_sub hi hj,h₁,h₂,sub_mul]

end
end HeatKernel.FirstFoot.JointRays
