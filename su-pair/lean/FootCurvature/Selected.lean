/-
The winding-one limits of the splitting derivatives. The tilt
drops out of the extracted coefficient exactly.
-/
import FootCurvature.Outer

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

open Sharp

variable {d r k i : ℕ} {y v t : ℝ}

def entry (d r k : ℕ) (y t : ℝ) :=
  if ht : 0 < t then Radial.selected d ht y r k 0 else 0

def scaled (d r k : ℕ) (y t : ℝ) :=
  exp ((1+y^2)*t) * (t⁻¹)^(r+k) * entry d r k y t

def tilted (d r k : ℕ) (y v t : ℝ) : Coeff :=
  if ht : 0 < t then (exp (t*y^2) * (t⁻¹)^(r+k)) •
    stretch (v*t) (Radial.coeff d ht y r k 0) else 0

theorem scaled_limit (k : ℕ) (hy : 0 < y) (hu : y < 1)
    (hd : 0 < d) (hr : d ≤ r) (hr' : r ≤ d+2) :
    Tendsto (scaled d r k y) atTop (𝓝 (target d r k y)) := by
  obtain ⟨v,hv,hv'⟩ := exists_between hu
  have h := normalized_response k hv' hy hv hd hr hr'
  have ht := eventually_gt_atTop (0:ℝ)
  have he := h.extract (P := tilted d r k y v)
    (ht.mono fun t ht => by
      rw [tilted,dif_pos ht]
      exact rapid_smul (tilt_rapid (Radial.fast _ _ _ _ _ _) _) _)
    (ht.mono fun t ht x => by
      rw [tilted,dif_pos ht,value_scale,tilt_value,Radial.represented,normalized])
  apply he.congr'
  filter_upwards [ht] with t ht
  simp only [scaled,entry,tilted,dif_pos ht,Radial.selected,Pi.smul_apply,smul_eq_mul,
    stretch,Int.cast_one,one_mul,factor,pow_zero,← Real.exp_neg]
  rw [show (1+y^2)*t = -(-(1-v)*t)+t*y^2+v*t by ring,exp_add,exp_add]
  ring

theorem limits (k : ℕ) (hd : 0 < d) (hy : 0 < y) (hu : y < 1) (hi : i ≤ 2) :
    Tendsto (scaled d (d+i) k y) atTop
      (𝓝 (amplitudeAt d y * ((-2)^i * (-2*y)^k))) := by
  have h : amplitude (d+1) (d+i) = -(2:ℝ)^d * (-2)^i := by
    rw [← wave_amplitude,amplitude,amplitude,pow_add,mul_assoc]
  convert scaled_limit k hy hu hd (show d ≤ d+i by omega) (by omega) using 2
  rw [target,h,amplitudeAt,Sharp.size]
  ring

def ratio (d i k : ℕ) (y t : ℝ) :=
  (t⁻¹)^(i+k) * (entry d (d+i) k y t / entry d d 0 y t)

theorem ratio_limit (k : ℕ) (hd : 0 < d) (hy : 0 < y) (hu : y < 1) (hi : i ≤ 2) :
    Tendsto (ratio d i k y) atTop (𝓝 ((-2)^i * (-2*y)^k)) := by
  have hz := limits 0 hd hy hu (i := 0) (by decide)
  simp only [pow_zero,mul_one,Nat.add_zero] at hz
  have he := (limits k hd hy hu hi).div hz (amplitude_pos d hy hu).ne'
  rw [mul_div_cancel_left₀ _ (amplitude_pos d hy hu).ne'] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Pi.div_apply,scaled,scaled,ratio,Nat.add_zero,Nat.add_assoc,pow_add,
    ← mul_assoc (exp _) ((t⁻¹)^d),mul_assoc (exp _ * (t⁻¹)^d),
    mul_div_mul_left _ _ (by positivity),mul_div_assoc]

end
end HeatKernel.FirstFoot.FootCurvature
