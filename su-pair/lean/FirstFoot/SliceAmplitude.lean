/-
The moving row contributes exactly y^d(y−1)^j. The differentiated row supplies its ordinary derivative.
-/
import FirstFoot.SliceLimits

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {y : ℝ}

def amplitude (d j : ℕ) (y : ℝ) := constant d j * (y^d*(y-1)^j)
def rate (d j : ℕ) (y : ℝ) := (d:ℝ)/y - j/(1-y)

theorem amplitude_ne (d j : ℕ) (hy : 0 < y) (hu : y < 1) : amplitude d j y ≠ 0 :=
  mul_ne_zero (constant_ne _ _) (mul_ne_zero (pow_ne_zero _ hy.ne')
    (pow_ne_zero _ (sub_ne_zero.mpr hu.ne)))

theorem ladder_value (d j : ℕ) (y : ℝ) :
    ladder (-1) (fun k => y^k) j d = y^d*(y-1)^j := by
  induction j generalizing d with
  | zero => simp [ladder]
  | succ j ih =>
    rw [ladder,ih,ih,pow_succ y,pow_succ (y-1)]
    ring

theorem ladder_deriv (d j : ℕ) (y : ℝ) :
    HasDerivAt (fun u => ladder (-1) (fun k => u^k) j d)
      (ladder (-1) (Sharp.gradient y) j d) y := by
  induction j generalizing d with
  | zero =>
    simpa [ladder,Sharp.gradient] using! (hasDerivAt_id' y).pow d
  | succ j ih => exact (ih (d+1)).fun_add ((ih d).const_mul (-1))

theorem ladder_rate (d j : ℕ) (hy : 0 < y) (hu : y < 1) :
    constant d j * ladder (-1) (Sharp.gradient y) j d = amplitude d j y * rate d j y := by
  have ha := (((hasDerivAt_id' y).log hy.ne').const_mul (d:ℝ)).fun_add
    ((((hasDerivAt_id' y).sub_const 1).log (sub_ne_zero.mpr hu.ne)).const_mul (j:ℝ))
  have hb := (ladder_deriv d j y).log
    (show _ ≠ 0 by rw [ladder_value]; exact right_ne_zero_of_mul (amplitude_ne d j hy hu))
  have heq : (fun u : ℝ => log (ladder (-1) (fun k => u^k) j d)) =ᶠ[𝓝 y]
      fun u => d*log u + j*log (u-1) := by
    filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with u h₀ h₁
    rw [ladder_value,log_mul (pow_ne_zero _ h₀.ne')
      (pow_ne_zero _ (sub_ne_zero.mpr h₁.ne)),log_pow,log_pow]
  have hh := hb.unique (ha.congr_of_eventuallyEq heq)
  rw [ladder_value] at hh
  have hn := right_ne_zero_of_mul (show constant d j * (y^d*(y-1)^j) ≠ 0 from amplitude_ne d j hy hu)
  rw [(div_eq_iff hn).mp hh,amplitude,rate]
  rw [← neg_sub y 1,div_neg]
  ring

end SliceLimit

end
end HeatKernel.FirstFoot
