/-
Certified final column ratios in dimensions 14 through 19.
-/
import ClassicalGroups.ColumnCriterion

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

open Ensemble (RatPoint)
open Ensemble.RatPoint

variable {B U C : RatPoint} {i y : ℕ}
theorem test14 : accepts 14 (fixed 8000000) (fixed 1500000) (fixed 800000)
    [0,306951,69104,20046,9352,7851,12614,40030,12614,7851,9352,20046,69104,306951] = true := by decide +kernel

theorem test15 : accepts 15 (fixed 8000000) (fixed 1500000) (fixed 800000)
    [0,350518,83477,23769,10120,7230,9247,21957,21957,9247,7230,10120,23769,83477,350518] = true := by decide +kernel

theorem test16 : accepts 16 (fixed 8000000) (fixed 1500000) (fixed 800000)
    [0,397098,100258,28358,11258,7052,7458,13859,46209,13859,7458,7052,11258,28358,100258,397098] = true := by decide +kernel

theorem test17 : accepts 17 (fixed 8000000) (fixed 1500000) (fixed 800000)
    [0,446690,119698,33942,12776,7189,6483,9778,25275,25275,9778,6483,7189,12776,33942,119698,446690] = true := by decide +kernel

theorem test18 : accepts 18 (fixed 8000000) (fixed 1500000) (fixed 800000)
    [0,499292,142066,40671,14711,7582,5979,7543,15643,54139,15643,7543,5979,7582,14711,40671,142066,499292] = true := by decide +kernel

theorem test19 : accepts 19 (fixed 8000000) (fixed 1500000) (fixed 800000)
    [0,554904,167643,48720,17119,8210,5780,6254,10712,29553,29553,10712,6254,5780,8210,17119,48720,167643,554904] = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem afterA (hl : 14 ≤ n) (hr : n ≤ 19) (j : Fin n)
    (ht : 8 ≤ n*t) : deriv (ShortTime.F j) t < 0 := by
  have he : (fixed 8000000).value ≤ n*t := by
    rw [fixed,value_frac (by decide)]
    norm_num at ht ⊢
    exact ht
  interval_cases n
  · exact after (by decide) test14 j he
  · exact after (by decide) test15 j he
  · exact after (by decide) test16 j he
  · exact after (by decide) test17 j he
  · exact after (by decide) test18 j he
  · exact after (by decide) test19 j he
end
end HeatKernel.FirstFoot.LateTime.Finite
