/-
Decay to fourth order uniformly on the entire moving window.
-/
import ClassicalGroups.MovingRadius

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

namespace Range
variable (w : Range m T z)
include w

theorem trim_pos : 0 < trim m := by
  have := w.rank
  have hh : 0 < log m := by linarith [w.large]
  unfold trim
  positivity

theorem distance : 1 ≤ m*(1-radius (trim m)) := by
  have hx := w.trim_pos
  have hy := (radius_simple hx w.short).2
  have h2 : trim m^2 ≤ 1 := by nlinarith [w.short]
  have hh : trim m^3 ≤ trim m := by nlinarith
  exact le_trans (b:=(m:ℝ)*trim m^3) (by rw [width_cube w.rank];linarith [w.large])
    (mul_le_mul_of_nonneg_left (hh.trans hy) (by positivity))

theorem decay_exponent :
    -T + 2*T*(radius (trim m)/(1+radius (trim m))) - m*log (radius (trim m)) ≤ -5*log m := by
  have hx := w.trim_pos
  have hy := mul_le_mul_of_nonneg_left (radius_slope hx.le w.short) (Nat.cast_nonneg (α:=ℝ) m)
  have ht : 2*m+2*m*trim m^2 ≤ T := by
    have he := w.inside
    rw [← width_sq] at he
    linarith [w.eq,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) m)]
  rw [(radius_simple hx w.short).1]
  linarith only [hy,width_cube w.rank,mul_le_mul_of_nonneg_right ht hx.le]

theorem W_small : W m T ≤ 1/(m:ℝ)^4 := by
  let r := radius (trim m)
  have hl : 0 < r := radius_pos w.trim_pos.le w.short
  have hu : r < 1 := radius_lt w.trim_pos
  have hr : 0 < 1-r := by linarith
  have hm := w.rank
  have hh := exp_le_exp.mpr w.decay_exponent
  change exp (-T+2*T*(r/(1+r)) - m*log r) ≤ _ at hh
  rw [exp_sub,exp_add,exp_nat_mul,exp_log hl,← neg_mul_eq_neg_mul,exp_neg (5*log m),
    show (5:ℝ) = ↑(5:ℕ) by norm_num,exp_nat_mul,exp_log (by positivity : 0 < (m:ℝ))] at hh
  unfold W
  refine (mul_le_mul_of_nonneg_left (circle_bound w.pos m hl hu) (exp_pos _).le).trans ?_
  rw [show exp (-T)*(exp (2*T*(r/(1+r)))/(1-r)/r^m) =
    exp (-T)*exp (2*T*(r/(1+r)))/r^m/(1-r) by ring]
  refine (div_le_div_of_nonneg_right hh hr.le).trans ?_
  field_simp
  have he : 1 ≤ m*(1-r) := w.distance
  linarith

end Range
end
end HeatKernel.FirstFoot.Layer
