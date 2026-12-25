/-
Two tilt evaluations isolate winding one and its compensated logarithmic derivative.
-/
import FirstFoot.SharpRemainder

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sharp

open Gaussian Wronskians Laurent Contour Terminal

variable {y : ℝ}

def amplitudeAt (d : ℕ) (y : ℝ) := size d * (y^d-y^(d+1))
def derivativeAt (d : ℕ) (y : ℝ) := size d * (gradient y d-gradient y (d+1))

theorem amplitude_pos (d : ℕ) (hy : 0 < y) (hu : y < 1) : 0 < amplitudeAt d y := by
  rw [amplitudeAt,pow_succ]
  exact mul_pos (size_pos _) (sub_pos.mpr (mul_lt_of_lt_one_right (by positivity) hu))

theorem value_limit (d : ℕ) (hy : 0 < y) (hu : y < 1) :
    Tendsto (contrast d value y) atTop (𝓝 (amplitudeAt d y)) :=
  contrast_limit hy hu fun _ hv hv' hu' => value_next d hv hv' hy hu'

theorem tangent_limit (d : ℕ) (hy : 0 < y) (hu : y < 1) :
    Tendsto (contrast d tangent y) atTop (𝓝 (derivativeAt d y)) :=
  contrast_limit hy hu fun _ hv hv' hu' => tangent_next d hv hv' hy hu'

theorem centered_limit (d : ℕ) (hy : 0 < y) (hu : y < 1) :
    Tendsto (contrast d centered y) atTop (𝓝 0) := by
  have hh := residual_limit d hy hu (φ := fun t => shift (d+1) t y)
    (a := fun t => centered (d+1) y (1-pace y) t - centered (d+1) y (1-2*pace y) t)
    (fun t ht => ((centered_sum (Nat.succ_pos d) ht hy hu (1-pace y)).sub
      (centered_sum (Nat.succ_pos d) ht hy hu (1-2*pace y))).congr_fun fun k => by rw [diff,mul_sub])
    (fun _ ht _ hk => shift_le (by omega) (zero_lt_one.trans_le ht) hy hu hk)
  unfold contrast
  simpa only [shift,sub_self,zero_mul,sub_zero] using hh

theorem shift_limit (d : ℕ) (hy : 0 < y) (hu : y < 1) :
    Tendsto (fun t => 2*t*y + Mixed.score (d+1) y t)
      atTop (𝓝 (derivativeAt d y / amplitudeAt d y)) := by
  have hv := value_limit d hy hu
  have hn := (amplitude_pos d hy hu).ne'
  have he := ((tangent_limit d hy hu).sub (centered_limit d hy hu)).div hv hn
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [hv.eventually_ne hn] with t ht
  rw [Pi.div_apply,div_eq_iff ht]
  unfold contrast centered
  ring

/-- The exact limit at the small physical time end. -/
def totalDeficit (m : ℕ) (y : ℝ) :=
  m*(cos (π*y)*π / sin (π*y)) - ((m:ℝ)-1)/y + 1/(1-y)

theorem ratio_eq (d : ℕ) (hy : 0 < y) (hu : y < 1) :
    derivativeAt d y / amplitudeAt d y = (d:ℝ)/y - 1/(1-y) := by
  rw [derivativeAt,amplitudeAt,mul_div_mul_left _ _ (size_pos d).ne']
  have he : gradient y d * y = (d:ℝ)*y^d := by
    cases d with
    | zero => simp [gradient]
    | succ d => simp [gradient,pow_succ,mul_assoc]
  rw [div_eq_iff (by rw [pow_succ]; exact
    (sub_pos.mpr (mul_lt_of_lt_one_right (by positivity) hu)).ne')]
  have hz : 0 < 1-y := sub_pos.mpr hu
  rw [show gradient y (d+1) = (d+1:ℝ)*y^d by simp [gradient],pow_succ]
  field_simp
  linear_combination he

theorem slope_limit (d : ℕ) (hy : 0 < y) (hu : y < 1) :
    Tendsto (Mixed.slope (d+1) y) atTop (𝓝 (-totalDeficit (d+1) y)) := by
  have hs := (shift_limit d hy hu).sub_const ((↑(d+1:ℕ):ℝ)*(cos (π*y)*π / sin (π*y)))
  have he : derivativeAt d y / amplitudeAt d y - (↑(d+1:ℕ):ℝ)*(cos (π*y)*π / sin (π*y)) =
      -totalDeficit (d+1) y := by
    rw [ratio_eq d hy hu,totalDeficit,Nat.cast_succ]
    ring
  rw [he] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (Mixed.corrected_deriv (Nat.succ_pos d) ht hy hu).deriv.symm

end Sharp

end
end HeatKernel.FirstFoot
