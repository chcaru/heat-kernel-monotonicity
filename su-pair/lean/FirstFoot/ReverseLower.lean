/-
Reflection of the labeled lower zeros and the turn derivative of the pinned slope.
-/
import FirstFoot.PaperIndex
import FirstFoot.ReverseZeros
import FirstFoot.IndexedSite

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t y : ℝ} {V : ℤ → ℝ}

theorem Lower.pinned (h : Lower m t V) (hm : 0 < m) (ht : 0 < t)
    (hy : 0 < y) (hu : y < 1) (i : ℤ) :
    HasDerivAt (fun u => Edge.h (Edge.coeff m t u) (V i)) (-1) y := by
  obtain ⟨Y,hY⟩ := Mixed.common_exists hm
  rw [(lower_exists_unique hm ht).unique h (hY.spec ht hm)]
  have hd : HasDerivAt (fun u => Mixed.slopeAt Y t u i) (-1) y :=
    (hasDerivAt_id' y).const_sub _
  apply (hd.add_const 1).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with u h0 h1
  rw [← hY.real_slope ht hm h0 h1,sub_add_cancel]

end ThetaRows

end
end HeatKernel.FirstFoot
