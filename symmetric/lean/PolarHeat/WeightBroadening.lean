/-
A quadratic error in the Gaussian weight costs one factor of time at the doubled time.
-/
import PolarHeat.LocalGaussian
import PolarHeat.GaussianSandwich

open Real Filter MeasureTheory
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section
namespace Comparison

variable {t m k w u a C B R r D : ℝ} {n : ℕ}

variable {X : Type} [MetricSpace X] {d : ℝ}
open Walk

lemma broaden (ht : 0 < t) (x y : X) :
    (t+dist x y ^ 2)*comparisonWeight d t (dist x y ^ 2) ≤
      (9*(2:ℝ)^d)*t*comparisonWeight d (2*t) (dist x y ^ 2) := by
  have h : Walk.bump t x y ≤ Walk.bump (2*t) x y := by
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sq_nonneg (dist x y)) ht.le]
  have ha : (t+dist x y ^ 2)*Walk.bump t x y ≤ 9*t*Walk.bump (2*t) x y := by
    linarith only [bump_broaden ht x y,mul_le_mul_of_nonneg_left h ht.le]
  have he : (2:ℝ)^d * (2*t)^(-d) = t^(-d) := by
    rw [Real.mul_rpow (by norm_num) ht.le,← mul_assoc,← Real.rpow_add (by norm_num),
      add_neg_cancel,Real.rpow_zero,one_mul]
  change (t+dist x y ^ 2)*(t^(-d)*Walk.bump t x y) ≤ 9*(2:ℝ)^d*t*((2*t)^(-d)*Walk.bump (2*t) x y)
  calc
    _ = t^(-d) * ((t+dist x y ^ 2)*Walk.bump t x y) := by ring
    _ ≤ t^(-d) * (9*t*Walk.bump (2*t) x y) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by rw [← he];ring

end Comparison

end
end PolarHeat.Riemann
