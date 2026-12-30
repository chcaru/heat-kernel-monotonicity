/-
The spherical arc and the chord have the same infinitesimal speed up to the radius.
-/
import PolarHeat.RoundProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

def angle (x y : UnitVec E) := arccos ⟪x.val,y.val⟫

lemma cosine (x y : UnitVec E) : cos (angle x y) = ⟪x.val,y.val⟫ := by
  have h := abs_real_inner_le_norm x.val y.val
  rw [x.property,y.property,mul_one,abs_le] at h
  exact cos_arccos h.1 h.2

lemma self_angle (x : UnitVec E) : angle x x = 0 := by simp [angle,x.property]

lemma chord (x y : UnitVec E) :
    ‖y.val - x.val‖ ^ 2 = angle x y ^ 2 * sinc (angle x y / 2) ^ 2 := by
  have h (u : ℝ) : u * sinc u = sin u := by
    by_cases hu : u = 0
    · simp [hu]
    rw [sinc_of_ne_zero hu,mul_div_cancel₀ _ hu]
  have hh := cos_two_mul' (angle x y / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cosine] at hh
  rw [norm_sub_sq_real,x.property,y.property,real_inner_comm]
  have he := sin_sq_add_cos_sq (angle x y / 2)
  rw [← h] at hh he
  linarith

lemma chord_speed {c : ℝ → UnitVec E} {v : E} {z : ℝ}
    (hc : HasDerivAt (fun t => (c t).val) v z) :
    Tendsto (fun t => ‖(c (z+t)).val - (c z).val‖^2 / t^2) (𝓝[≠] 0) (𝓝 (‖v‖^2)) := by
  have hh := (hasDerivAt_iff_tendsto_slope_zero.mp hc).norm.pow 2
  refine hh.congr' (Eventually.of_forall fun t => ?_)
  simp only [norm_smul,mul_pow,norm_inv,inv_pow,Real.norm_eq_abs,sq_abs,div_eq_mul_inv]
  ring

lemma arc_speed (r : ℝ) {c : ℝ → UnitVec E} {v : E} {z : ℝ}
    (hc : HasDerivAt (fun t => (c t).val) v z) :
    Tendsto (fun t => arc r (c z) (c (z+t))^2 / t^2) (𝓝[≠] 0)
      (𝓝 (r^2 * ‖v‖^2)) := by
  have ht : Tendsto (fun t : ℝ => z+t) (𝓝[≠] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add
      (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  have hu := (continuous_arccos.tendsto _).comp
    ((tendsto_const_nhds (x := (c z).val)).inner (𝕜 := ℝ) (hc.continuousAt.tendsto.comp ht))
  have hv : Tendsto (fun t => sinc (angle (c z) (c (z+t))/2)) (𝓝[≠] 0) (𝓝 1) := by
    have ha : Tendsto (fun t => angle (c z) (c (z+t))) (𝓝[≠] 0)
        (𝓝 (angle (c z) (c z))) := hu
    rw [self_angle] at ha
    simpa [Function.comp_def] using (continuous_sinc.tendsto _).comp (ha.div_const 2)
  have he := (chord_speed hc).div (hv.pow 2) (by norm_num)
  rw [one_pow,div_one] at he
  refine ((tendsto_const_nhds (x := r^2)).mul he).congr' ?_
  filter_upwards [hv.eventually_ne one_ne_zero] with t ht'
  unfold arc
  rw [Pi.div_apply,chord]
  change _ = (r * angle (c z) (c (z+t)))^2 / t^2
  rw [mul_pow,div_right_comm,mul_div_cancel_right₀ _ (pow_ne_zero 2 ht'),mul_div_assoc]
end
end PolarHeat.Round
