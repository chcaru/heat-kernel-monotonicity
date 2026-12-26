/-
The entire law reflects at m, including all masses and the original row labels.
-/
import FirstFoot.ReverseLower
import FirstFoot.ReverseWeights
import FirstFoot.ReverseCDF

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {p r m : ℕ} {t y : ℝ} {q : IntegerLaw}

theorem represents_self (m : ℕ) (t : ℝ) : Represents m t (coeff m t) :=
  fun _ _ _ => ⟨1,one_ne_zero,(one_smul ℝ _).symm⟩

theorem IndexedLaw.reverse (h : IndexedLaw m (p+1) t y (coeff m t) q)
    (hpr : p+1+(r+1) = m) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    IndexedLaw m (r+1) t (1-y) (coeff m t) (q.reflectAt m) := by
  obtain ⟨Y,hY,he⟩ := h
  refine ⟨Y,hY,fun i => ?_⟩
  let k : ℤ := m-1-i
  have hs := (he k).fun_sub ((hY.pinned (by omega) ht hy hu k).sub_const (p+1:ℝ))
  have hc := (show HasDerivAt _ _ (1-(1-y)) by rw [sub_sub_cancel]; exact hs).comp
    (1-y) ((hasDerivAt_id' (1-y)).const_sub 1)
  refine (hc.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [reflect_cdf]
    unfold k
    ring
  filter_upwards [lt_mem_nhds (show 0 < 1-y by linarith),gt_mem_nhds (show 1-y < 1 by linarith)]
    with u h0 h1
  have hr := reverse_tail hpr ht (show 0 < 1-u by linarith) (by linarith) (Y k)
  rw [sub_sub_cancel,show 2*t-Y k = Y i by
    rw [show Y k = _ from hY.reverse_all hm ht i,sub_sub_cancel]] at hr
  exact hr

end Edge

end
end HeatKernel.FirstFoot
