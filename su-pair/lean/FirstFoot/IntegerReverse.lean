/-
Reflection with no restrictions on the winding index.
-/
import FirstFoot.IntegerPeriod

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {j k : ℤ} {t y : ℝ}

theorem weightsZ_reverse (m : ℕ) (ht : 0 < t) (y x : ℝ) (j k : ℤ) :
    weightsZ (m-j) (coeff m t (1-y)) (2*t-x) (-k) =
      weightsZ j (coeff m t y) x k := by
  rw [weightsZ,weightsZ,show -k+((m:ℤ)-j) = m-(k+j) by omega,reverse_period m ht,reverse_period m ht,
    mul_div_mul_comm,← exp_sub,mul_right_comm,← exp_add,mul_comm]
  push_cast
  congr 2
  ring

theorem tailZ_reverse (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (j : ℤ) (x : ℝ) :
    tailZ (m-j) (coeff m t (1-y)) (2*t-x) =
      tailZ j (coeff m t y) x - (h (coeff m t y) x - j) := by
  rw [tailZ_eq hm ht (by linarith) (by linarith),tailZ_eq hm ht hy hu,← weightsZ_slope hm ht hy hu]
  have hs := weightsZ_sum m ht j y x
  refine reverse_stein (weightsZ_reverse m ht y x j) hs.summable
    (weightsZ_first _ ht _ _ _).summable (weightsZ_sum _ ht _ _ _).summable
    (weightsZ_first _ ht _ _ _).summable ?_ ?_
  · rw [totalSum,hs.tsum_eq]
    exact (div_pos (mul_pos (exp_pos _) (eval_pos hm ht hy hu _)) (coeff_pos hm ht hy hu _)).ne'
  simp [weightsZ,(coeff_pos hm ht hy hu j).ne']

theorem LawZ.reflect {q : IntegerLaw} (h : LawZ m j t y (coeff m t) q)
    (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    LawZ m (m-j) t (1-y) (coeff m t) (q.reflectAt m) := by
  obtain ⟨Y,hY,he⟩ := h
  refine ⟨Y,hY,fun i => ?_⟩
  let k : ℤ := m-1-i
  have hs := (he k).fun_sub ((hY.pinned hm ht hy hu k).sub_const (j:ℝ))
  have hc := (show HasDerivAt _ _ (1-(1-y)) by rw [sub_sub_cancel]; exact hs).comp
    (1-y) ((hasDerivAt_id' (1-y)).const_sub 1)
  refine (hc.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [reflect_cdf]
    unfold k
    ring
  filter_upwards [lt_mem_nhds (show 0 < 1-y by linarith),gt_mem_nhds (show 1-y < 1 by linarith)]
    with u h0 h1
  have hr := tailZ_reverse hm ht (show 0 < 1-u by linarith) (by linarith) j (Y k)
  rw [sub_sub_cancel,show 2*t-Y k = Y i by
    rw [show Y k = _ from hY.reverse_all hm ht i,sub_sub_cancel]] at hr
  exact hr

end Edge

end
end HeatKernel.FirstFoot
