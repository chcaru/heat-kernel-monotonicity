/-
The turn derivative of the Gaussian series is itself represented by a differentiable series.
-/
import FirstFoot.SlopeLimit

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

open Mixed
variable {m : ℕ} {t y : ℝ}

theorem turn_rep (m r : ℕ) (ht : 0 < t) :
    Gaussian.Represents (fun σ y x => exp (-(y*x))*stripped m σ y t x r) := by
  let w := consecutive (m+1)
  have h (j : Fin (m+1)) := ((pure_rep r (w j) ht).scale ((-1:ℝ)^j.val)).mul
    (common_rep ht (w ∘ j.succAbove))
  have hh := Gaussian.Represents.sum univ _ h
  convert hh using 1
  funext σ y x
  rw [stripped,det,Matrix.det_succ_row_zero,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Matrix.of_apply,first,Function.comp_apply]
  change exp _ * (_ * _ * minorAt (w ∘ j.succAbove) (common m σ) t x) = _
  unfold w
  ring

theorem smooth_coeff (m σ : ℕ) (ht : 0 < t) :
    ∃ A : Series, (coefficients m 1 σ ht 0).d = A.f := by
  obtain ⟨A,hA⟩ := turn_rep m 1 ht
  dsimp only at hA
  refine ⟨(A.sign σ).center 0,?_⟩
  funext y
  refine Wronskians.determine (c := 0) ((coefficients m 1 σ ht 0).bound_d.rapid _)
    (((A.sign σ).center 0).bound.rapid _) fun x => ?_
  change _ = Wronskians.value 0 (recenter 0 (signed σ (A.f y))) x
  rw [recenter_value,← hA,byTime_value _ _ _ 0 _ _ ht,byTime_change _ _ _ _ ht,← mul_assoc,
    ← exp_add,← mul_assoc,← exp_add,show -x + -(y*x) + (y+1)*x = 0 by ring,exp_zero,one_mul]

theorem score_continuous (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    ContinuousAt (fun z => score m z t) y := by
  obtain ⟨A,hA⟩ := smooth_coeff m (m+1) ht
  have hn := f_ne hm ht hy hu 0
  have hh := (A.deriv 0 y).continuousAt.div
    ((coefficients m 1 (m+1) ht 0).deriv 0 y).continuousAt hn
  apply hh.congr
  filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with z hz hz'
  rw [score,(log_coeff_deriv hm ht hz hz' 0).deriv,Mixed.ratio,atTime,atTime,rowA,rowB,
    byTime_change _ _ _ _ ht,byTime_base _ _ _ _ ht,hA]
  rfl

end SlopeLimit

end
end HeatKernel.FirstFoot
