/-
Uniform two-sided bounds from the moving approximation and bounds on its normalization.
-/
import PolarHeat.TrialComparisonAt

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Riemann
noncomputable section
open Real

variable {d t R C u k m r A B : ℝ} {n : ℕ}

def comparisonWeight (d t D : ℝ) := t^(-d) * exp (-D/(4*t))

namespace Comparison

theorem mono {D D' : ℝ} (d : ℝ) (ht : 0 < t) (h : D ≤ D') :
    comparisonWeight d t D' ≤ comparisonWeight d t D :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg h) (by positivity))) (by positivity)

theorem tail {D : ℝ} (ht : 0 < t) (hs : t ≤ 1/8) (hd : 0 ≤ d) (h : D ≤ R) :
    t * exp (-R/(4*t)) ≤ comparisonWeight d t D / 8 := by
  have hp := one_le_rpow_of_pos_of_le_one_of_nonpos ht (show t ≤ 1 by linarith)
    (neg_nonpos.mpr hd)
  refine le_trans ?_ (div_le_div_of_nonneg_right (mono d ht h) (by norm_num : (0:ℝ) ≤ 8))
  rw [comparisonWeight,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

theorem upper (ht : 0 < t) (hs : t ≤ 1/8) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (ha : 0 < A) (hm : A ≤ m) (hk : 0 ≤ k)
    (hu : 0 ≤ u) (hb : u ≤ C * comparisonWeight d t (r^2))
    (he : |u-k*m| ≤ t^(n+1)*u + t * exp (-R/(4*t))) :
    |k| ≤ ((2*C+1)/A) * comparisonWeight d t (min (r^2) R) := by
  let w := comparisonWeight d t (min (r^2) R)
  have hw : 0 < w := by unfold w comparisonWeight;positivity
  have hh : u ≤ C*w := hb.trans (mul_le_mul_of_nonneg_left (mono d ht (min_le_left _ _)) hc)
  have ht' : t^(n+1)*u ≤ u :=
    mul_le_of_le_one_left hu (pow_le_one₀ ht.le (by linarith))
  have hh' : t * exp (-R/(4*t)) ≤ w/8 := tail ht hs hd (min_le_right _ _)
  rw [abs_of_nonneg hk,div_mul_eq_mul_div,le_div_iff₀ ha]
  change k*A ≤ _ * w
  linarith [(abs_le.mp he).1,mul_le_mul_of_nonneg_left hm hk]

theorem lower (ht : 0 < t) (hs : t ≤ 1/8) (hd : 0 ≤ d)
    (ha : 0 < B) (hm : m ≤ B) (hk : 0 ≤ k) (hr : r^2 ≤ R)
    (hu : comparisonWeight d t (r^2) / 2 ≤ u)
    (he : |u-k*m| ≤ t^(n+1)*u + t * exp (-R/(4*t))) :
    (1/(4*B)) * comparisonWeight d t (r^2) ≤ k := by
  let w := comparisonWeight d t (r^2)
  have hw : 0 < w := by unfold w comparisonWeight;positivity
  have hh : w/2 ≤ u := hu
  have ht' : t^(n+1)*u ≤ (1/8)*u := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [pow_succ]
    exact (mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le (by linarith))).trans hs
  have hh' : t * exp (-R/(4*t)) ≤ w/8 := tail ht hs hd hr
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  change 1*w ≤ _
  linarith [(abs_le.mp he).2,mul_le_mul_of_nonneg_left hm hk]
end Comparison
end
end PolarHeat.Riemann
