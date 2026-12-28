/-
Single product tests for ranks five through thirteen.
-/
import ClassicalGroups.ReducedTest

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

open Ensemble (RatPoint)
open Ensemble.RatPoint

theorem few5 : trimTest 5 1 4 (fixed 9860000) (fixed 1000000) (fixed 280000)
    [0,5265,504,504,5265] = true := by decide +kernel

theorem few6 : trimTest 6 1 5 (fixed 9860000) (fixed 1000000) (fixed 280000)
    [0,6721,363,258,363,6721] = true := by decide +kernel

theorem few7 : trimTest 7 1 6 (fixed 9860000) (fixed 1000000) (fixed 280000)
    [0,8507,333,101,101,333,8507] = true := by decide +kernel

theorem few8 : accepts 8 (fixed 9860000) (fixed 3000000) (fixed 600000)
    [0,78313,18792,23572,184888,23572,18792,78313] = true := by decide +kernel

theorem few9 : accepts 9 (fixed 9860000) (fixed 3000000) (fixed 600000)
    [0,95961,20756,17432,69038,69038,17432,20756,95961] = true := by decide +kernel

theorem few10 : accepts 10 (fixed 9860000) (fixed 3000000) (fixed 600000)
    [0,115761,23748,14972,35573,347797,35573,14972,23748,115761] = true := by decide +kernel

theorem few11 : accepts 11 (fixed 9860000) (fixed 3000000) (fixed 600000)
    [0,137694,27691,14172,22786,126895,126895,22786,14172,27691,137694] = true := by decide +kernel

theorem few12 : accepts 12 (fixed 9860000) (fixed 3000000) (fixed 600000)
    [0,161749,32600,14315,16987,60464,678706,60464,16987,14315,32600,161749] = true := by decide +kernel

theorem few13 : accepts 13 (fixed 9860000) (fixed 3000000) (fixed 600000)
    [0,187917,38532,15114,14117,35014,244076,244076,35014,14117,15114,38532,187917] = true := by decide +kernel
end
end HeatKernel.FirstFoot.LateTime.Finite
