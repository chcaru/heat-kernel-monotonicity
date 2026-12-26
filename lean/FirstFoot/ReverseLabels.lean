/-
Reflection is intrinsic to the prescribed CDF and independent of the choice of coefficient normalization.
-/
import FirstFoot.ReverseLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {j m : ℕ} {t y : ℝ} {ht : 0 < t} {q : IntegerLaw}

theorem LawFrom.reflect (h : LawFrom m (j-1) ht y q)
    (hj : 0 < j) (hu : j < m) (hm : 0 < m) (hy : 0 < y ∧ y < 1) :
    LawFrom m (m-j-1) ht (1-y) (q.reflectAt m) := by
  let r := m-j-1
  have hr : r+1 = m-j := by unfold r; omega
  cases j with
  | zero => omega
  | succ p =>
    have he := (Edge.indexed_iff (show 0 < p+1 by omega) hm ht hy (Edge.represents_self m t)).mpr h
    have h' := he.reverse (r := r) (by omega) hm ht hy.1 hy.2
    rw [hr] at h'
    exact (Edge.indexed_iff (by omega) hm ht ⟨by linarith [hy.2],by linarith [hy.1]⟩
      (Edge.represents_self m t)).mp h'

theorem LawFrom.central (h : LawFrom (2*j) (j-1) ht (1/2) q) (hj : 0 < j) :
    q.reflectAt (2*j) = q ∧ q.mean = j := by
  have hr := h.reflect (by omega) (by omega) (by omega) (by norm_num)
  rw [show 2*j-j=j by omega,show (1:ℝ)-1/2=1/2 by norm_num] at hr
  have he := hr.unique (lower_exists_unique (by omega) ht) h
  have hu := q.reflect_mean (2*j)
  rw [he] at hu
  push_cast at hu
  exact ⟨he,by linarith only [hu]⟩

end ThetaRows

end
end HeatKernel.FirstFoot
