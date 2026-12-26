/-
Strict convexity on the closed half-line and the induced strict secant order.
-/
import FirstFoot.AxisSigns
import Mathlib.Analysis.Convex.Deriv

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

open Set
variable {n edge : ℕ} (m : Motion n edge) {a i j : ℤ} {T : ℝ}

theorem inner_convex (ha : -1 ≤ a) (hu : a ≤ n-2) (hi : i = (a+1)/2) :
    StrictConvexOn ℝ (Ici 0) (fun t => pairCenter (m.X t) a i) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici _) (m.continuous_center _ _) ?_
  rw [interior_Ici]
  intro t ht
  have he : deriv (fun s => pairCenter (m.X s) a i) =ᶠ[𝓝 t]
      fun s => pairCenter (m.v s) a i := by
    filter_upwards [lt_mem_nhds (show 0 < t from ht)] with s hs
    exact (m.velocity_center a i s hs).deriv
  change 0 < deriv (deriv (fun s => pairCenter (m.X s) a i)) t
  rw [he.deriv_eq,(m.accel_center a i t ht).deriv]
  exact m.inner_positive ht ha hu hi

theorem inner_ratio (ha : -1 ≤ a) (hu : a ≤ n-2) (hi : i = (a+1)/2) :
    StrictMonoOn (fun t => pairCenter (m.X t) a i/t) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : 0 < s := hs
  have ht' : 0 < t := ht
  have h := (m.inner_convex ha hu hi).secant_strict_mono
    self_mem_Ici hs'.le ht'.le hs'.ne' ht'.ne' hst
  have hz : pairCenter (m.X 0) a i = 0 := by simp [pairCenter,m.zero]
  simpa only [hz,sub_zero] using h

end Motion

end
end HeatKernel.FirstFoot
