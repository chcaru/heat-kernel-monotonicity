/-
The even transport coefficient on the full open interval between adjacent integral walls.
-/
import PolarHeat.TransportZero

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Triple
noncomputable section

variable {x y z C : ℝ} {p : ℝ → ℝ}

def regularG := Function.update g 0 (-(π^2)/3)

@[simp] lemma regularG_zero : regularG 0 = -(π^2)/3 := Function.update_self ..

lemma regularG_active (hx : x ≠ 0) : regularG x = g x := Function.update_of_ne hx _ _

lemma regularG_cont (hx : |x| < 1) : ContinuousAt regularG x := by
  by_cases hz : x = 0
  · subst x
    exact continuousAt_update_same.mpr g_limit
  apply (g_deriv ⟨abs_pos.mpr hz,hx⟩).continuousAt.congr
  filter_upwards [continuousAt_id.eventually_ne hz] with y hy
  exact (regularG_active hy).symm

lemma regularG_even : Function.Even regularG := by
  intro x
  by_cases hz : x = 0
  · simp [hz]
  rw [regularG_active (neg_ne_zero.mpr hz),regularG_active hz,g,g,trigonometric_law.odd,
    rational_law.odd]
  ring

end
end PolarHeat.ClassicalType.Triple
