/-
Certified final column ratios in dimensions 20 through 31.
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
theorem test20 : accepts 20 (fixed 8500000) (fixed 1000000) (fixed 800000)
    [0,225986,28130,3410,507,105,32,16,12,15,32,15,12,16,32,105,507,3410,28130,225986] = true := by decide +kernel

theorem test21 : accepts 21 (fixed 8500000) (fixed 1000000) (fixed 800000)
    [0,248658,32741,4038,588,114,32,14,9,10,16,16,10,9,14,32,114,588,4038,32741,248658] = true := by decide +kernel

theorem test22 : accepts 22 (fixed 8500000) (fixed 1000000) (fixed 800000)
    [0,272436,37924,4774,685,127,33,13,7,7,9,18,9,7,7,13,33,127,685,4774,37924,272436] = true := by decide +kernel

theorem test23 : accepts 23 (fixed 8500000) (fixed 1000000) (fixed 800000)
    [0,297321,43727,5632,801,143,35,12,6,5,5,9,9,5,5,6,12,35,143,801,5632,43727,297321] = true := by decide +kernel

theorem test24 : accepts 24 (fixed 8500000) (fixed 1000000) (fixed 800000)
    [0,323313,50196,6628,939,162,37,12,6,4,4,5,11,5,4,4,6,12,37,162,939,6628,50196,323313] = true := by decide +kernel

theorem test25 : accepts 25 (fixed 8500000) (fixed 1000000) (fixed 800000)
    [0,350412,57382,7780,1102,185,40,12,5,3,3,3,5,5,3,3,3,5,12,40,185,1102,7780,57382,350412] = true := by decide +kernel

theorem test26 : accepts 26 (fixed 8500000) (fixed 1000000) (fixed 800000)
    [0,378617,65337,9108,1294,213,44,12,5,3,2,2,3,6,3,2,2,3,5,12,44,213,1294,9108,65337,378617] = true := by decide +kernel

theorem test27 : accepts 27 (fixed 8500000) (fixed 1000000) (fixed 800000)
    [0,407928,74115,10631,1519,246,49,13,5,2,2,2,2,3,3,2,2,2,2,5,13,49,246,1519,10631,74115,407928] = true := by decide +kernel

theorem test28 : accepts 28 (fixed 8500000) (fixed 1000000) (fixed 800000)
    [0,438346,83770,12374,1783,285,55,14,5,2,2,1,1,2,4,2,1,1,2,2,5,14,55,285,1783,12374,83770,438346] = true := by decide +kernel

theorem test29 : accepts 29 (fixed 8500000) (fixed 1000000) (fixed 800000)
    [0,469870,94359,14362,2092,331,62,15,5,2,1,1,1,1,2,2,1,1,1,1,2,5,15,62,331,2092,14362,94359,469870] = true := by decide +kernel

theorem test30 : accepts 30 (fixed 8500000) (fixed 1000000) (fixed 800000)
    [0,502500,105944,16622,2451,386,70,16,5,2,1,1,1,1,1,2,1,1,1,1,1,2,5,16,70,386,2451,16622,105944,502500] = true := by decide +kernel

theorem test31 : accepts 31 (fixed 8500000) (fixed 1000000) (fixed 800000)
    [0,536237,118583,19184,2867,450,80,17,5,2,1,1,1,1,1,1,1,1,1,1,1,1,2,5,17,80,450,2867,19184,118583,536237] = true := by decide +kernel

set_option maxHeartbeats 400000 in
theorem afterB (hl : 20 ≤ n) (hr : n ≤ 31) (j : Fin n)
    (ht : 8.5 ≤ n*t) : deriv (ShortTime.F j) t < 0 := by
  have he : (fixed 8500000).value ≤ n*t := by
    rw [fixed,value_frac (by decide)]
    norm_num at ht ⊢
    exact ht
  interval_cases n
  · exact after (by decide) test20 j he
  · exact after (by decide) test21 j he
  · exact after (by decide) test22 j he
  · exact after (by decide) test23 j he
  · exact after (by decide) test24 j he
  · exact after (by decide) test25 j he
  · exact after (by decide) test26 j he
  · exact after (by decide) test27 j he
  · exact after (by decide) test28 j he
  · exact after (by decide) test29 j he
  · exact after (by decide) test30 j he
  · exact after (by decide) test31 j he
end
end HeatKernel.FirstFoot.LateTime.Finite
