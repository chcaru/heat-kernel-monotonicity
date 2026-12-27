/-
Space and time data of the turn variation with coefficients frozen at the evaluation time.
-/
import FirstFoot.MixedBase

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n m : ℕ} {t y c : ℝ}

def g (m : ℕ) (t c y : ℝ) := ratio (rowA m c y) (rowB m c y) t

theorem eval_B (ht : 0 < t) (hn : (A m ht c).f y 0 ≠ 0) (x : ℝ) :
    (tangent m y).eval t x - (x+g m t c y)*(upper m y).eval t x =
      (A m ht c).f y 0 * exp ((y+1)*x) * Wronskians.value c (B m ht c y) x := by
  rw [unscaled m ht x c,B_eq,offset_value ((A m ht c).bound.rapid _)
    ((A m ht c).bound_d.rapid _),atTime,atTime,rowA,rowB,byTime_base _ _ _ _ ht,
    byTime_change _ _ _ _ ht]
  unfold A at hn ⊢
  unfold g rowA rowB
  field_simp

theorem eval_time (f : Heat n) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun u => f.eval u x) (f.wr.K t x).a t := by
  simpa only [Heat.eval,zero_mul,add_zero] using (f.wr.chain ht (hasDerivAt_const t x)).a

theorem eval_delta (ht : 0 < t) (hn : (A m ht c).f y 0 ≠ 0) (x : ℝ) :
    ((tangent m y).wr.K t x).a - (x+g m t c y)*((upper m y).wr.K t x).a =
      (A m ht c).f y 0 * exp ((y+1)*x) * Wronskians.value c (delta m t c y) x := by
  have he := (eval_time (tangent m y) ht x).fun_sub
    ((eval_time (upper m y) ht x).const_mul (x+g m t c y))
  apply he.unique
  apply ((change_value (rowA m c y) (rowB m c y) ht c x).const_mul
    ((A m ht c).f y 0 * exp ((y+1)*x))).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [unscaled m hu x c]
  have h : atTime (rowA m c y) t = (A m ht c).f y := by
    rw [atTime,rowA,byTime_base _ _ _ _ ht]; rfl
  rw [h]
  unfold g
  field_simp

end Mixed

end
end HeatKernel.FirstFoot
