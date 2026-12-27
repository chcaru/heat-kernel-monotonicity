/-
The velocity bound uses the work done since time zero. It allows the gap difference to decrease.
-/
import FirstFoot.GapWork

open Real Filter Set
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pressure

/-- The argument only needs G to stay below its final value. -/
theorem past {T ν : ℝ} {G w v w' v' : ℝ → ℝ}
    (ht : 0 < T) (hν : 0 ≤ ν)
    (hcw : ContinuousOn w (Icc 0 T)) (hcv : ContinuousOn v (Icc 0 T))
    (hz : w 0 = 0) (hz' : v 0 = 0)
    (hdw : ∀ t ∈ Ioo 0 T, HasDerivAt w (w' t) t)
    (hdv : ∀ t ∈ Ioo 0 T, HasDerivAt v (v' t) t)
    (hw : ∀ t ∈ Icc 0 T, 0 ≤ w t) (hv : ∀ t ∈ Ioo 0 T, 0 ≤ v t)
    (hg : 0 < G T) (hG : ∀ t ∈ Ioo 0 T, 0 < G t ∧ G t ≤ G T)
    (hww : ∀ t ∈ Ioo 0 T, w' t ≤ ν*v t)
    (hvv : ∀ t ∈ Ioo 0 T, force (G t)-force (G t+w t) ≤ v' t) :
    2*work (G T) (w T) ≤ ν*(v T)^2 := by
  let H := fun t => ν*v t^2-2*work (G T) (w t)
  let D := fun t => 2*ν*v t*v' t - 2*(force (G T)-force (G T+w t))*w' t
  have hc : ContinuousOn H (Icc 0 T) := by
    refine (continuousOn_const.mul (hcv.pow 2)).sub
      (continuousOn_const.mul (fun t h => ?_))
    exact (work_deriv hg (hw t h)).continuousAt.comp_continuousWithinAt (hcw t h)
  have hd (t) (h : t ∈ Ioo 0 T) : HasDerivAt H (D t) t := by
    have hh := (work_deriv hg (hw t (Ioo_subset_Icc_self h))).comp t (hdw t h)
    apply ((((hdv t h).pow 2).const_mul ν).sub (hh.const_mul 2)).congr_deriv
    dsimp [D]
    ring
  have hm : MonotoneOn H (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc _ _) hc ?_ ?_
    · intro t h
      rw [interior_Icc] at h
      exact (hd t h).hasDerivWithinAt
    intro t h
    rw [interior_Icc] at h
    have hw' := hw t (Ioo_subset_Icc_self h)
    have hf := (frozen (hG t h).1 (hG t h).2 hw').trans (hvv t h)
    have hp := sub_nonneg.mpr (force_anti hg (add_pos_of_pos_of_nonneg hg hw')
      (le_add_of_nonneg_right hw'))
    dsimp only [D]
    linarith only [mul_le_mul_of_nonneg_left (hww t h) hp,
      mul_le_mul_of_nonneg_left hf (mul_nonneg hν (hv t h))]
  have h := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  simpa [H,hz,hz',sub_nonneg] using h

end Pressure

end
end HeatKernel.FirstFoot
