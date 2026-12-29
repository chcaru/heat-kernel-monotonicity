/-
Scalar primitive for the B3 transport equation. The scaled primitive vanishes at the origin.
-/
import PolarHeat.CotangentLaw

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Triple
noncomputable section


variable {x y z C : ℝ} {p : ℝ → ℝ}



def g (x : ℝ) := (ct x-rt x)/x

def gp (x : ℝ) := ((rt x ^ 2-ct x ^ 2-π^2)*x-(ct x-rt x))/x^2

lemma g_deriv (h : active x) : HasDerivAt g (gp x) x := by
  apply (((trigonometric_law.deriv h).sub (rational_law.deriv h)).div
    (hasDerivAt_id' x) h.ne).congr_deriv
  simp only [gp,Pi.sub_apply]
  ring

lemma gp_continuous (h : active x) : ContinuousAt gp x := by
  have h₁ := (trigonometric_law.deriv h).continuousAt
  have h₂ := (rational_law.deriv h).continuousAt
  exact (((((h₂.pow 2).sub (h₁.pow 2)).sub continuousAt_const).mul
    continuousAt_id).sub (h₁.sub h₂)).div (continuousAt_id.pow 2) (pow_ne_zero _ h.ne)

lemma g_primitive (h : active x) :
    g x + x*gp x = rt x ^ 2-ct x ^ 2-π^2 := by
  unfold g gp
  field_simp [h.ne]
  ring

lemma small_difference : Tendsto (fun x => ct x-rt x) (𝓝[≠] 0) (𝓝 0) := by
  have hd := (((hasDerivAt_cos 0).sub sinc_derivative).comp_of_eq (0:ℝ)
    ((hasDerivAt_id' 0).const_mul π) (by simp)).tendsto_slope_zero
  simp only [Function.comp_def,Pi.sub_apply,zero_add,mul_zero,cos_zero,sinc_zero,
    sin_zero,neg_zero,sub_self,sub_zero,smul_eq_mul,zero_mul] at hd
  have hc' := ((show Continuous (fun x : ℝ => π*x) by fun_prop).continuousWithinAt
      (x := 0) (s := {0}ᶜ)).tendsto
  rw [mul_zero] at hc'
  have hc := sinc_derivative.continuousAt.tendsto.comp hc'
  simp only [Function.comp_def,sinc_zero] at hc
  have hl := hd.div hc one_ne_zero
  rw [zero_div] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin,hc.eventually_ne one_ne_zero] with y hy hs
  have hp := mul_ne_zero pi_ne_zero (show y ≠ 0 from hy)
  rw [sinc_of_ne_zero hp] at hs
  simp only [Pi.div_apply,sinc_of_ne_zero hp,ct,rt,cot_eq_cos_div_sin]
  have hy' : y ≠ 0 := hy
  have hsin : sin (π*y) ≠ 0 := by intro he; apply hs;rw [he,zero_div]
  field_simp [pi_ne_zero]
  ring_nf
  rw [mul_inv_cancel₀ (show sin (y*π) ≠ 0 by rwa [mul_comm])]
  ring

lemma small_g (hx : x ≠ 0) :
    Tendsto (fun t => t*g (t*x)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t => t*x) (𝓝[>] (0:ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_id.mul continuous_const : Continuous (fun t : ℝ => t*x)).tendsto 0)
        (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact mul_ne_zero (ne_of_gt ht') hx
  have hl := (small_difference.comp ht).div_const x
  rw [zero_div] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  simp only [Function.comp_apply,g]
  field_simp [ne_of_gt (show 0 < t from ht')]
end
end PolarHeat.ClassicalType.Triple
