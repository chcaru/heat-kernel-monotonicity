/-
The transport function has limiting value minus pi squared over three.
-/
import PolarHeat.CubicSineLimit

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Triple
noncomputable section

variable {x y z C : ℝ} {p : ℝ → ℝ}

theorem g_limit : Tendsto g (𝓝[≠] (0:ℝ)) (𝓝 (-(π^2)/3)) := by
  have ha : Tendsto (fun x => π*x) (𝓝[≠] (0:ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using! (continuous_const.mul continuous_id :
        Continuous fun x => π*x).continuousWithinAt (x := 0) (s := {0}ᶜ) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero pi_ne_zero (show x ≠ 0 from hx)
  have ht := (continuous_sinc.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
  rw [sinc_zero] at ht
  have hh := (((cubic.div ht one_ne_zero).const_mul (π^2)).comp ha)
  rw [div_one,show π^2 * (-1/3) = -(π^2)/3 by ring] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin,(ht.comp ha).eventually_ne one_ne_zero] with x hx hs
  have hn : x ≠ 0 := hx
  have hp := mul_ne_zero pi_ne_zero hn
  change sinc (π*x) ≠ 0 at hs
  rw [sinc_of_ne_zero hp] at hs
  have hsin : sin (π*x) ≠ 0 := by intro he; apply hs; rw [he,zero_div]
  simp only [Function.comp_apply,Pi.div_apply,g,ct,rt,cot_eq_cos_div_sin,sinc_of_ne_zero hp]
  field_simp [pi_ne_zero]

end
end PolarHeat.ClassicalType.Triple
