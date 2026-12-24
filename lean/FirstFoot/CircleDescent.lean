/-
Descent from arbitrarily large periods. The comparison is strict on every
pair of consecutive nondegenerate intervals, including at the endpoints.
-/
import FirstFoot.CircleTransfer

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

variable {T x y z : ℝ}

theorem Compared.doubled (hc : Compared (2*T)) (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ T) : 0 < sec (K (2*T) 1) (2*x) (2*y) := by
  have hx' : 0 ≤ 2*x := by positivity
  have hxy' : 2*x < 2*y := by linarith
  exact (sec_pos hx' hxy').mpr (hc.strict ⟨hx',by linarith⟩ ⟨by linarith, by linarith⟩ hxy')

theorem Compared.halve (hc : Compared (2*T)) (ht : 0 < T) : Compared T := by
  have hp := descent_pos ht hc
  have h0 := at_zero.Kpos ht 0
  constructor
  · intro x hx y hy hxy
    have h1 := at_zero.Kpos ht x
    have h2 := at_zero.Kpos ht y
    have hx1 := at_zero.pos x
    have hy1 := at_zero.pos y
    have hd := hc.doubled hx.1 hxy hy.2
    rw [← sec_pos hx.1 hxy, sec_transfer ht hx.1 hxy]
    positivity
  · intro x y z hx hxy hyz hz
    have hy := hx.trans hxy.le
    have h1 := at_zero.Kpos ht x
    have h2 := at_zero.Kpos ht y
    have h3 := at_zero.Kpos ht z
    have hx1 := at_zero.pos x
    have hy1 := at_zero.pos y
    have hz1 := at_zero.pos z
    have hd := hc.doubled hx hxy (hyz.le.trans hz)
    have hs := hc.slopes (2*x) (2*y) (2*z) (by positivity) (by linarith) (by linarith)
      (by linarith)
    rw [sec_transfer ht hy hyz, sec_transfer ht hx hxy]
    exact mul_lt_mul_of_pos_of_nonneg' (mul_lt_mul_of_pos_of_nonneg'
      (mul_lt_mul_of_pos_of_nonneg' (mul_lt_mul_of_pos_left hs hp)
        (adjacent_factor ht hx hxy.le hyz.le hz) (by positivity) (by positivity))
      (factor_mono ht hx hxy.le (hyz.le.trans hz)) (by positivity) (by positivity))
      (factor_mono ht hy hyz.le hz) (by positivity) (by positivity)

theorem compared (ht : 0 < T) : Compared T := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (20/T) (show 1 < (2:ℝ) by norm_num)
  replace hj := (div_lt_iff₀ ht).mp hj
  induction j generalizing T with
  | zero => exact large_compared (by simpa using hj.le)
  | succ j ih =>
    rw [pow_succ, mul_assoc] at hj
    exact (ih (by positivity) hj).halve ht

end
end HeatKernel.FirstFoot.Circle
