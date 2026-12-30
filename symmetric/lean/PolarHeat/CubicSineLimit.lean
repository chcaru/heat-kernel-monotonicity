/-
A cubic sine limit for the removable singularity in the transport coefficient.
-/
import Mathlib.Analysis.Calculus.LHopital
import PolarHeat.TransportFunction

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Triple
noncomputable section

variable {x y z C : ℝ} {p : ℝ → ℝ}

theorem cubic :
    Tendsto (fun x : ℝ => (x * cos x - sin x) / x^3) (𝓝[≠] 0) (𝓝 (-1/3)) := by
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => -x * sin x) (g' := fun x => 3*x^2)
  · filter_upwards with x
    convert! (((hasDerivAt_id' x).mul (hasDerivAt_cos x)).sub (hasDerivAt_sin x)) using 1
    ring
  · filter_upwards with x
    simpa using! (hasDerivAt_id' x).pow 3
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (show x ≠ 0 from hx))
  · simpa using! ((continuous_id.mul continuous_cos).sub continuous_sin).continuousWithinAt
      (x := 0) (s := {0}ᶜ) |>.tendsto
  · simpa using! (continuous_id.pow 3 : Continuous fun x : ℝ => x^3).continuousWithinAt
      (x := 0) (s := {0}ᶜ) |>.tendsto
  have ht := (continuous_sinc.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto.neg.div_const 3
  rw [sinc_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x ≠ 0 := hx
  simp only [sinc_of_ne_zero hn]
  field_simp

end
end PolarHeat.ClassicalType.Triple
