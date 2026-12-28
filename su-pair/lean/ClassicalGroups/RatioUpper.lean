/-
Certified final column ratios in dimensions 32 through 39.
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
theorem test32 : accepts 32 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,346547,50329,5435,552,60,8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,8,60,552,5435,50329,346547] = true := by decide +kernel

theorem test33 : accepts 33 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,368351,55951,6219,639,69,9,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,9,69,639,6219,55951,368351] = true := by decide +kernel

theorem test34 : accepts 34 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,390826,62040,7099,740,80,10,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,10,80,740,7099,62040,390826] = true := by decide +kernel

theorem test35 : accepts 35 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,413973,68619,8084,855,93,11,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,11,93,855,8084,68619,413973] = true := by decide +kernel

theorem test36 : accepts 36 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,437790,75716,9183,987,107,13,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,13,107,987,9183,75716,437790] = true := by decide +kernel

theorem test37 : accepts 37 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,462278,83357,10408,1138,124,15,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,15,124,1138,10408,83357,462278] = true := by decide +kernel

theorem test38 : accepts 38 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,487437,91570,11771,1309,143,17,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,17,143,1309,11771,91570,487437] = true := by decide +kernel

theorem test39 : accepts 39 (fixed 9000000) (fixed 1000000) (fixed 800000)
    [0,513267,100382,13282,1503,166,20,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,20,166,1503,13282,100382,513267] = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem afterC (hl : 32 ≤ n) (hr : n ≤ 39) (j : Fin n)
    (ht : 9 ≤ n*t) : deriv (ShortTime.F j) t < 0 := by
  have he : (fixed 9000000).value ≤ n*t := by
    rw [fixed,value_frac (by decide)]
    norm_num at ht ⊢
    exact ht
  interval_cases n
  · exact after (by decide) test32 j he
  · exact after (by decide) test33 j he
  · exact after (by decide) test34 j he
  · exact after (by decide) test35 j he
  · exact after (by decide) test36 j he
  · exact after (by decide) test37 j he
  · exact after (by decide) test38 j he
  · exact after (by decide) test39 j he
end
end HeatKernel.FirstFoot.LateTime.Finite
