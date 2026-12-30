/-
Translate the scaled profile into the sheet normalization of the midpoint argument.
-/
import PolarHeat.OffProfile
import PolarHeat.SheetRegular

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

open Bridge PDE

namespace ExpansionAt
variable {c z : D} (a : ExpansionAt (z-c) G d F b)

def factor (a : ExpansionAt x G d F b) (t : ℝ) := (a.mass * reversePulse d t x)⁻¹

theorem unweighted (ht : 0 < t) :
    unweight (2*t) c z (fun y => G t (y-c)) =ᶠ[𝓝 z]
      a.factor t • (fun y => a.profile t (y-c)) := by
  have he : Tendsto (fun y => y-c) (𝓝 z) (𝓝 (z-c)) :=
    (continuous_id.sub continuous_const).tendsto _
  filter_upwards [he.eventually a.profile_eq] with y hy
  simp only [unweight,Pi.smul_apply,smul_eq_mul,factor,hy t ht]
  have hd := (mul_pos a.positive (reversePulse_pos d ht (z-c))).ne'
  apply mul_left_cancel₀ hd
  rw [mul_inv_cancel_left₀ hd,
    reversePulse,reversePulse,heatPhase_eq,heatPhase_eq]
  have hh : exp (t⁻¹ * (‖z-c‖^2 / 4)) *
      exp ((‖y-c‖^2 - ‖z-c‖^2) / (2*(2*t))) = exp (t⁻¹ * (‖y-c‖^2 / 4)) := by
    rw [← exp_add];congr 1;ring
  rw [← hh]
  ring

lemma normalized :
    Tendsto (fun t => scale (fun r => (G r 0)⁻¹) (‖z-c‖^2/2) t * a.factor t)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hm := a.positive
  have hv := a.diagonal.mul_const a.mass
  rw [div_mul_cancel₀ _ hm.ne'] at hv
  have he := hv.inv₀ one_ne_zero
  rw [inv_one] at he
  refine he.congr' ?_
  filter_upwards with t
  simp only [scale,factor,reversePulse,heatPhase_eq,
    show ‖z-c‖^2/2/(2*t) = t⁻¹*(‖z-c‖^2/4) by ring,mul_inv_rev]
  have hd := (exp_pos (t⁻¹*(‖z-c‖^2/4))).ne'
  field_simp
end ExpansionAt
end
end PolarHeat.Riemann
