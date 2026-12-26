/-
Strict positivity on the right and vanishing at the midpoint of the central edge.
-/
import FirstFoot.RightSegment
import FirstFoot.ReverseProfile
import FirstFoot.IndexedMonotone

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n j : ℕ} {T D : ℝ}

theorem central_slope (hj : 0 < j) (ht : 0 < T) :
    Mixed.indexedSlope (2*j) j (1/2) T = 0 := by
  have h := Mixed.reverse_slope (m := 2*j) (j := j) (by omega) (by omega) ht (1/2)
  rw [show 2*j-j = j by omega,show (1:ℝ)-1/2=1/2 by norm_num] at h
  linarith only [h]

theorem central_mixed (hj : 0 < j) (ht : 0 < T) :
    HasDerivAt (Mixed.indexedSlope (2*j) j (1/2)) 0 T := by
  apply (hasDerivAt_const T (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  exact central_slope hj hs

theorem right_mixed (hj : j < n-1) (hn : n ≤ 2*j) (ht : 0 < T) (hD : D ∈ rightInterval n j) :
    HasDerivAt (Mixed.indexedSlope (n-1) j D) (2*((windingRight hj hn ht hD).mean-j)) T := by
  cases j with
  | zero => omega
  | succ p =>
    rw [Nat.cast_succ]
    exact Mixed.mixed_from p (by omega) ht (right_open hj hn hD).1 hD.2
      (right_spec hj hn ht hD)

theorem right_mixed_pos (hj : j < n-1) (hn : n ≤ 2*j) (ht : 0 < T) (hD : D ∈ rightInterval n j) :
    0 < deriv (Mixed.indexedSlope (n-1) j D) T := by
  rw [(right_mixed hj hn ht hD).deriv]
  exact mul_pos (by norm_num) (sub_pos.mpr (right_mean hj hn ht hD).2)

theorem right_slope_strictMonoOn (hj : j < n-1) (hn : n ≤ 2*j) (hD : D ∈ rightInterval n j) :
    StrictMonoOn (Mixed.indexedSlope (n-1) j D) (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ ht => (right_mixed hj hn ht hD).continuousAt.continuousWithinAt)
    (fun _ ht => right_mixed_pos hj hn (interior_subset ht) hD)

theorem right_slope_pos (hj : j < n-1) (hn : n ≤ 2*j) (ht : 0 < T) (hD : D ∈ rightInterval n j) :
    0 < Mixed.indexedSlope (n-1) j D T := by
  have he := Mixed.reverse_slope (by omega) hj.le ht D
  exact neg_lt_zero.mp (he ▸ left_slope_neg (by omega) (by omega) ht (right_reflect hj hD))

end
end HeatKernel.FirstFoot
