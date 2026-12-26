/-
The minimum on axis zero and maximum on axis two are valid barriers for every degree and turn.
-/
import FirstFoot.FreePair

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

variable {x : ℝ} {X U : ℤ → ℝ}

theorem Gaps.free_left (hg : Gaps X U) (hu : Tails U)
    (hl : ∀ i, x ≤ pairCenter X 0 i) (d : ℝ) :
    Cost (fun t => π/2 - lift U d x t + offset t (d-x)) := by
  refine difference_cost (a := fun i => x-U i) (b := fun i => U (2-i)-x)
    (fun i => ?_) (fun t ht => ?_)
  · have h := hl (i-1)
    rw [pairCenter,show 0-(i-1) = 2-i-1 by ring] at h
    linarith only [h,(hg i).1,(hg (2-i)).1]
  have h := (paired_sum x hu ht).neg
  unfold lift offset
  rw [show 2*(π/2-(atom (π-t) (d-x)+phase U x t)+(atom (π-t) (d-x)-(π-t)/2)) =
    -(2*(phase U x t-t/2)) by ring]
  exact h.congr_fun (fun i => by ring)

theorem Gaps.free_right (hg : Gaps X U) (hu : Tails U)
    (hr : ∀ i, pairCenter X 2 i ≤ x) (d : ℝ) :
    Cost (fun t => lift U d x t - π/2 + offset t (x-d)) := by
  refine difference_cost (a := fun i => U (2-i)-x) (b := fun i => x-U i)
    (fun i => ?_) (fun t ht => ?_)
  · have h := hr i
    unfold pairCenter at h
    linarith only [h,(hg i).2,(hg (2-i)).2]
  rw [show x-d = -(d-x) by ring,offset_odd ht]
  unfold lift offset
  convert paired_sum x hu ht using 1
  ring

end RayCount

end
end HeatKernel.FirstFoot
