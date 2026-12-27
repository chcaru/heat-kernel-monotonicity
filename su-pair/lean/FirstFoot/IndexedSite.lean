/-
Recover the velocity identity at every shifted positive coefficient from the first moment.
-/
import FirstFoot.IntegralCoeff
import FirstFoot.PaperTail
import FirstFoot.MixedSite

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {Y : Jets.Path m} {y t : ℝ}

theorem Common.real_slope (h : Common Y) (ht : 0 < t) (hm : 0 < m)
    (hy : 0 < y) (hu : y < 1) (i : ℤ) :
    Edge.h (Edge.coeff m t y) (Y.X t i) - 1 = slopeAt Y t y i := by
  obtain ⟨a,ha,hp,hd⟩ := h.at_site ht hm hy hu 0 i
  unfold Evaluates P A at hp hd
  rw [atRadius_D,actual_weights,add_zero] at hd
  rw [actual_weights,add_zero] at hp
  rw [← Edge.slope_eq hm ht hy hu,Laurent.slope,totalSum,totalSum,hd.tsum_eq,hp.tsum_eq]
  field_simp

theorem Common.site_from (h : Common Y) (p : ℕ) (ht : 0 < t) (hm : 0 < m)
    (hy : 0 < y) (hu : y < 1) (c : ℝ) (i : ℤ) :
    ∃ a, 0 < a ∧ Evaluates (Y.X t i-c) (P m ht c (y+p)) a ∧
      Evaluates (Y.X t i-c) (D (P m ht c (y+p))) (a*slopeAt Y t (y+p) i) := by
  have hs := Edge.sum_from m p ht y (Y.X t i)
  have hd := Edge.sum_from_first m p ht y (Y.X t i)
  have hp := Edge.eval_pos hm ht hy hu (Y.X t i)
  have hc := Edge.coeff_pos hm ht hy hu (p+1)
  have ha := div_pos (mul_pos (exp_pos (-((p:ℝ)+1)*Y.X t i)) hp) hc
  have he := Edge.slope_from p hm ht hy hu (Y.X t i)
  rw [Laurent.slope,totalSum,totalSum,hd.tsum_eq,hs.tsum_eq,
    show Edge.h (Edge.coeff m t y) (Y.X t i)-(p+1:ℝ) = slopeAt Y t (y+p) i by
      rw [add_comm (p:ℝ) 1,← sub_sub,h.real_slope ht hm hy hu]; unfold slopeAt; ring] at he
  unfold Evaluates P A
  rw [atRadius_D,actual_weights,add_zero,weights_turn]
  refine ⟨_,ha,hs,?_⟩
  rw [mul_comm,← (div_eq_iff ha.ne').mp he]
  exact hd

end Mixed

end
end HeatKernel.FirstFoot
