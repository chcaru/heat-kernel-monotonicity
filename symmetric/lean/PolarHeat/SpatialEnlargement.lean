/-
Extending the quadratic Gaussian comparison outside the normal ball.
-/
import PolarHeat.GaussianSandwich

open Real Filter MeasureTheory
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section
namespace Comparison

variable {t m k w u a C B R r D : ℝ} {n : ℕ}

lemma enlarge (ht : 0 < t) (hw : 0 ≤ w) (hB : 0 ≤ B) (ha : 0 ≤ a) (hr : 0 < r)
    (hu : 0 ≤ u) (hm : u ≤ B*w) (h : D < r → |u-w| ≤ a*(t+D^2)*w) :
    |u-w| ≤ (a+(B+1)/r^2)*(t+D^2)*w := by
  have hp : 0 < t+D^2 := by positivity
  by_cases he : D < r
  · exact (h he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp.le) hw)
  have hh : B+1 ≤ (a+(B+1)/r^2)*(t+D^2) := by
    refine (le_of_eq (div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')).symm).trans ?_
    exact mul_le_mul (le_add_of_nonneg_left ha)
      (by nlinarith [le_of_not_gt he]) (sq_nonneg _) (by positivity)
  exact le_trans (abs_le.mpr ⟨by nlinarith,by nlinarith⟩ : |u-w| ≤ (B+1)*w)
    (mul_le_mul_of_nonneg_right hh hw)

lemma combine (ht : 0 < t) (hs : t ≤ 1) (hw : 0 ≤ w) (hB : 0 ≤ B)
    (hu : 0 ≤ u) (hm : u ≤ B*w) (h : |u-w| ≤ a*(t+D^2)*w)
    (he : |u-k*m| ≤ t^(n+1)*u + t*Real.exp (-R/(4*t))) (hR : Real.exp (-R/(4*t)) ≤ t) :
    |k*m-w| ≤ (a+B)*(t+D^2)*w + t*t := by
  have hh : t^(n+1) ≤ t := by
    rw [pow_succ]
    exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le hs)
  refine (abs_sub_le _ u _).trans ?_
  rw [abs_sub_comm (k*m)]
  linarith only [he,h,mul_le_mul hh hm hu ht.le,mul_le_mul_of_nonneg_left hR ht.le,
    show 0 ≤ B*D^2*w by positivity]

end Comparison

end
end PolarHeat.Riemann
