/-
Logarithm of one off-cut Jacobi factor and its derivative,
including the removable singularity at the pole.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section



lemma sinc_remainder (t : ℝ) : |sinc t - 1| ≤ t ^ 2 / 2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (sinc_le_one t))]
  wlog ht : 0 ≤ t generalizing t
  · simpa using this (-t) (neg_nonneg.mpr (le_of_not_ge ht))
  rcases ht.eq_or_lt with he|he
  · simp [← he]
  obtain ⟨x,hx,hc⟩ := exists_hasDerivAt_eq_slope sin cos he
    continuous_sin.continuousOn (fun y _ => hasDerivAt_sin y)
  rw [sin_zero, sub_zero, sub_zero, ← sinc_of_ne_zero he.ne'] at hc
  nlinarith [one_sub_sq_div_two_le_cos (x := x), sq_le_sq₀ hx.1.le ht |>.mpr hx.2.le]

lemma sinc_derivative : HasDerivAt sinc 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have ht : Tendsto (fun t : ℝ => |t|/2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun t : ℝ => |t|/2) (𝓝 0) (𝓝 (|(0:ℝ)|/2)) from
        (continuous_abs.div_const (2 : ℝ)).tendsto 0) (s := {0}ᶜ))
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hn : t ≠ 0 := ht'
  rw [Function.comp_apply, zero_add, sinc_zero, smul_eq_mul, abs_mul, abs_inv,
    inv_mul_le_iff₀ (abs_pos.mpr hn), ← mul_div_assoc, ← sq, sq_abs]
  exact sinc_remainder t

def logFactor (x : ℝ) := -log (sinc (π*x))

def fSlope (x : ℝ) := 1/x - π * cot (π*x)

lemma logFactor_deriv {x : ℝ} (hx : x = 0 ∨ sin (π*x) ≠ 0) :
    HasDerivAt logFactor (fSlope x) x := by
  rcases hx with hx|hx
  · subst x
    have hd := (sinc_derivative.log (by simp)).neg.comp_of_eq 0
      ((hasDerivAt_id' (0:ℝ)).const_mul π) (by simp)
    simpa [fSlope, logFactor, Function.comp_def, cot_eq_cos_div_sin] using! hd
  have hz : π*x ≠ 0 := by intro he; simp [he] at hx
  have he := (hasDerivAt_id' x).const_mul π
  have hd := ((he.sin.div he hz).log (div_ne_zero hx hz)).neg
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  swap
  · filter_upwards [he.continuousAt.eventually_ne hz] with y hy
    simp only [logFactor, sinc_of_ne_zero hy, Pi.neg_apply, Pi.div_apply]
  simp only [fSlope, cot_eq_cos_div_sin, Pi.div_apply]
  have hn := right_ne_zero_of_mul hz
  field_simp
  ring
end
end PolarHeat
