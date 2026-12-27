/-
Exact reflection before and after Gaussian normalization, for all indices including both ends.
-/
import FirstFoot.ReverseCoeff
import FirstFoot.IndexedProfile

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m j : ℕ} {t : ℝ}

theorem reverse_profile (hj : j ≤ m) (ht : 0 < t) (y : ℝ) :
    indexedProfile m (m-j) t (1-y) = indexedProfile m j t y := by
  rw [indexedProfile,indexedProfile,Nat.cast_sub hj,Nat.cast_sub hj,reverse_period m ht,
    mul_sub π, mul_one,sin_pi_sub,← mul_assoc,← exp_add,Int.cast_natCast]
  congr 3
  field_simp
  ring

theorem reverse_corrected (hm : 0 < m) (hj : j ≤ m) (ht : 0 < t) (y : ℝ) :
    indexedCorrected m (m-j) t (1-y) = indexedCorrected m j t y := by
  have hp : 0 < (m:ℝ) := by positivity
  rw [indexedCorrected,indexedCorrected,reverse_profile hj ht,Nat.cast_sub hj,
    show 1-y-(↑m-↑j)/(m:ℝ) = -(y-j/(m:ℝ)) by field_simp; ring,neg_sq]

theorem reverse_slope (hm : 0 < m) (hj : j ≤ m) (ht : 0 < t) (y : ℝ) :
    indexedSlope m (m-j) (1-y) t = -indexedSlope m j y t := by
  have h := deriv_comp_const_sub (fun u => log (indexedCorrected m (m-j) t u)) 1 y
  simp only [reverse_corrected hm hj ht] at h
  unfold indexedSlope
  rw [h,neg_neg]

end Mixed

end
end HeatKernel.FirstFoot
