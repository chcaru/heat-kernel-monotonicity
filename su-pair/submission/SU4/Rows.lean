/-
Exact table in the moving-minimum proof. No computed facts are imported.
-/
import SU4.Block

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


set_option maxHeartbeats 1000000

lemma row15 : Row block15 15 6131 287054 2765 := by
  apply certify
  · constructor
    · intro f g h
      unfold block15
      gcongr <;> exact h _ (by decide)
    · intro f g s h
      unfold block15
      repeat' first | apply HasDerivAt.add | apply HasDerivAt.const_mul | exact h _
    · intro f
      unfold block15
      ring
  · norm_num [check,block15,wRate,w,sine]
  · norm_num [check,block15,wAccel,w,sine]
  · norm_num [block15,wJerk,w]

lemma row20 : Row block20 20 (-3686) 124481 576 := by
  apply certify
  · constructor
    · intro f g h
      unfold block20
      gcongr <;> exact h _ (by decide)
    · intro f g s h
      unfold block20
      repeat' first | apply HasDerivAt.add | apply HasDerivAt.const_mul | exact h _
    · intro f
      unfold block20
      ring
  · norm_num [check,block20,wRate,w,sine]
  · norm_num [check,block20,wAccel,w,sine]
  · norm_num [block20,wJerk,w]

lemma row32 : Row block32 32 289 (-14554) 113 := by
  apply certify
  · constructor
    · intro f g h
      unfold block32
      gcongr <;> exact h _ (by decide)
    · intro f g s h
      unfold block32
      repeat' first | apply HasDerivAt.add | apply HasDerivAt.const_mul | exact h _
    · intro f
      unfold block32
      ring
  · norm_num [check,block32,wRate,w,sine]
  · norm_num [check,block32,wAccel,w,sine]
  · norm_num [block32,wJerk,w]

lemma row36 : Row block36 36 (-61) 3061 26 := by
  apply certify
  · constructor
    · intro f g h
      unfold block36
      gcongr <;> exact h _ (by decide)
    · intro f g s h
      unfold block36
      repeat' first | apply HasDerivAt.add | apply HasDerivAt.const_mul | exact h _
    · intro f
      unfold block36
      ring
  · norm_num [check,block36,wRate,w,sine]
  · norm_num [check,block36,wAccel,w,sine]
  · norm_num [block36,wJerk,w]

lemma row39 : Row block39 39 (-16) (-1087) 36 := by
  apply certify
  · constructor
    · intro f g h
      unfold block39
      gcongr <;> exact h _ (by decide)
    · intro f g s h
      unfold block39
      repeat' first | apply HasDerivAt.add | apply HasDerivAt.const_mul | exact h _
    · intro f
      unfold block39
      ring
  · norm_num [check,block39,wRate,w,sine]
  · norm_num [check,block39,wAccel,w,sine]
  · norm_num [block39,wJerk,w]

lemma row48 : Row block48 48 1 (-49) 1 := by
  apply certify
  · constructor
    · intro f g h
      unfold block48
      gcongr <;> exact h _ (by decide)
    · intro f g s h
      unfold block48
      repeat' first | apply HasDerivAt.add | apply HasDerivAt.const_mul | exact h _
    · intro f
      unfold block48
      ring
  · norm_num [check,block48,wRate,w,sine]
  · norm_num [check,block48,wAccel,w,sine]
  · norm_num [block48,wJerk,w]

end
end HeatKernel.FirstFoot.Witness
