/-
Certified final column ratios in dimensions 40 through 48.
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
theorem test40 : accepts 40 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,539769,109822,14955,1724,191,23,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,23,191,1724,14955,109822,539769] = true := by decide +kernel

theorem test41 : accepts 41 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,566941,119920,16805,1973,221,26,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,26,221,1973,16805,119920,566941] = true := by decide +kernel

theorem test42 : accepts 42 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,594784,130705,18845,2254,255,30,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,30,255,2254,18845,130705,594784] = true := by decide +kernel

theorem test43 : accepts 43 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,623298,142208,21092,2572,293,34,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,5,34,293,2572,21092,142208,623298] = true := by decide +kernel

theorem test44 : accepts 44 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,652483,154461,23562,2929,338,39,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,5,39,338,2929,23562,154461,652483] = true := by decide +kernel

theorem test45 : accepts 45 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,682338,167496,26272,3330,388,45,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,6,45,388,3330,26272,167496,682338] = true := by decide +kernel

theorem test46 : accepts 46 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,712865,181346,29241,3780,446,52,7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,7,52,446,3780,29241,181346,712865] = true := by decide +kernel

theorem test47 : accepts 47 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,744063,196043,32489,4283,511,60,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,8,60,511,4283,32489,196043,744063] = true := by decide +kernel

theorem test48 : accepts 48 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,775932,211622,36036,4846,586,69,9,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,9,69,586,4846,36036,211622,775932] = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem afterD (hl : 40 ≤ n) (hr : n ≤ 48) (j : Fin n)
    (ht : 9 ≤ n*t) : deriv (ShortTime.F j) t < 0 := by
  have he : (fixed 9000000).value ≤ n*t := by
    rw [fixed,value_frac (by decide)]
    norm_num at ht ⊢
    exact ht
  interval_cases n
  · exact after (by decide) test40 j he
  · exact after (by decide) test41 j he
  · exact after (by decide) test42 j he
  · exact after (by decide) test43 j he
  · exact after (by decide) test44 j he
  · exact after (by decide) test45 j he
  · exact after (by decide) test46 j he
  · exact after (by decide) test47 j he
  · exact after (by decide) test48 j he
end
end HeatKernel.FirstFoot.LateTime.Finite
