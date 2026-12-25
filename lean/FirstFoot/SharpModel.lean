/-
The true positive coefficient has the sharp leading constant at every interior turn.
-/
import FirstFoot.SharpLimit

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sharp

open Gaussian Wronskians Laurent Contour Terminal

variable {y : ℝ}

def leading (d : ℕ) (y t : ℝ) :=
  (t⁻¹)^d * exp ((1+y^2)*t) * Edge.coeff (d+1) t y 1

theorem leading_eq (d : ℕ) (y t : ℝ) :
    scale (pace y) d t * diff (d+1) t y 1 =
      (1-exp (-(pace y*t)))*leading d y t := by
  have h (v : ℝ) : exp (pace y*t)*mass (d+1) t y v 1 =
      exp ((pace y+v-1)*t)*exp ((1+y^2)*t)*Edge.coeff (d+1) t y 1 := by
    rw [mass,Int.cast_one,one_mul,← mul_assoc,← exp_add,← exp_add]
    congr 2
    ring
  rw [scale,diff,mul_comm (exp _),mul_assoc,mul_sub,h,h,
    show pace y+(1-pace y)-1 = 0 by ring,
    show pace y+(1-2*pace y)-1 = -pace y by ring,zero_mul,exp_zero,neg_mul,leading]
  ring

theorem leading_limit (d : ℕ) (hy : 0 < y) (hu : y < 1) :
    Tendsto (leading d y) atTop (𝓝 (amplitudeAt d y)) := by
  have hr := residual_limit d hy hu (φ := fun _ _ => 1)
    (a := fun t => value (d+1) y (1-pace y) t - value (d+1) y (1-2*pace y) t)
    (fun t ht => ((mass_sum (d+1) ht y (1-pace y)).sub
      (mass_sum (d+1) ht y (1-2*pace y))).congr_fun fun k => by rw [one_mul]; rfl)
    (fun t ht k hk => by
      have h : (1:ℝ) ≤ |(k:ℝ)| := by
        exact_mod_cast (show (1:ℤ) ≤ |k| by have := abs_pos.mpr hk; omega)
      rw [abs_one]
      nlinarith)
  have he : Tendsto (fun t => 1-exp (-(pace y*t))) atTop (𝓝 1) := by
    simpa only [Function.comp_apply,id_eq,sub_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (pace_pos hu))).const_sub (1:ℝ)
  have hh := ((value_limit d hy hu).sub hr).div he one_ne_zero
  rw [sub_zero,div_one] at hh
  apply hh.congr'
  filter_upwards [he.eventually_ne one_ne_zero] with t ht
  rw [Pi.div_apply,div_eq_iff ht,mul_comm (leading d y t),← leading_eq]
  unfold contrast
  ring

/-- Limiting spatial factor, after dropping the time-dependent scalar. -/
def model (d : ℕ) (y : ℝ) := y^d * (1-y) / sin (π*y)^(d+1)

theorem model_pos (d : ℕ) (hy : 0 < y) (hu : y < 1) : 0 < model d y :=
  div_pos (mul_pos (by positivity) (sub_pos.mpr hu)) (pow_pos (Mixed.sine hy hu) _)

def normalize (d : ℕ) (t : ℝ) :=
  (t⁻¹)^d * exp ((1-1/(↑(d+1:ℕ):ℝ))*t)

theorem normalized (d : ℕ) (t y : ℝ) :
    normalize d t * Mixed.corrected (d+1) t y = leading d y t / sin (π*y)^(d+1) := by
  have he : (1-1/(↑(d+1:ℕ):ℝ))*t +
      t*↑(d+1:ℕ)/(↑(d+1:ℕ)+1:ℝ)*(y-1/(↑(d+1:ℕ):ℝ))^2 +
      t*(1+y)^2/(↑(d+1:ℕ)+1:ℝ) = (1+y^2)*t := by
    field_simp
    ring
  rw [normalize,Mixed.corrected,Mixed.profile,leading,← mul_div_assoc,← mul_div_assoc,
    ← mul_assoc,← mul_assoc,mul_assoc ((t⁻¹)^d) (exp _) (exp _),← exp_add,
    mul_assoc _ (exp _) (exp _),← exp_add,he]

theorem model_limit (d : ℕ) (hy : 0 < y) (hu : y < 1) :
    Tendsto (fun t => normalize d t * Mixed.corrected (d+1) t y)
      atTop (𝓝 (size d * model d y)) := by
  have hh := (leading_limit d hy hu).div_const (sin (π*y)^(d+1))
  rw [amplitudeAt,pow_succ y,← mul_one_sub] at hh
  simp only [normalized,model,div_eq_mul_inv,mul_assoc] at hh ⊢
  exact hh

theorem ratio_limit (d : ℕ) {a b : ℝ} (ha : 0 < a) (hua : a < 1) (hb : 0 < b) (hub : b < 1) :
    Tendsto (fun t => Mixed.corrected (d+1) t b / Mixed.corrected (d+1) t a)
      atTop (𝓝 (model d b / model d a)) := by
  have he := (model_limit d hb hub).div (model_limit d ha hua)
    (mul_pos (size_pos _) (model_pos _ ha hua)).ne'
  rw [mul_div_mul_left _ _ (size_pos d).ne'] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact mul_div_mul_left _ _ (show normalize d t ≠ 0 by unfold normalize; positivity)

end Sharp

end
end HeatKernel.FirstFoot
