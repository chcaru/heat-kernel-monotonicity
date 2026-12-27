/-
Apply the strict sign at the foot before integrating. The radial
identity then holds after integration at every interior edge point.
Continuity moves the argument to the increasing side.
-/
import CommonRay.EdgeLine
import CommonRay.Mixture

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory
variable {d : ℕ} {t y : ℝ} {ν : Measure ℝ}

theorem edge_velocity (d : ℕ) (ht : 0 < t) (y : ℝ) :
    velocity (by omega) (tangentEdge d) t (endpoint d y) =
      edge d t (index (le_refl t)) y / factor (d+2) t t := by
  have hd := first (show 0 < d+2 by omega) ht (edge_tangent d) (endpoint d y) 0
  rw [ray_start,mul_one] at hd
  have he := ((edge_deriv d ht (index (le_refl t)) y).div_const
    (factor (d+2) t t)).add_const (Weyl.kernel t (0:Vec (d+2))).re
  have hh := he.comp_of_eq 0 ((hasDerivAt_id' 0).const_add y) (add_zero y).symm
  rw [mul_one] at hh
  refine hd.unique (hh.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  simp only [Function.comp_apply,endpoint_line]
  exact density_ray d ht (le_refl t) _ (axis_tangent d _).path 1

theorem axis_velocity (d : ℕ) (ht : 0 < t) (y : ℝ) :
    velocity (by omega) (axis d y) t (endpoint d y) =
      radial d t (index (le_refl t)) y 1 / factor (d+2) t t := by
  have hd := first (show 0 < d+2 by omega) ht (axis_tangent d y) 1 1
  simp only [one_mul] at hd
  have he := ((radial_deriv d ht (index (le_refl t)) y 1).div_const
    (factor (d+2) t t)).add_const (Weyl.kernel t (0:Vec (d+2))).re
  exact hd.unique (he.congr_of_eventuallyEq
    (Eventually.of_forall (density_ray d ht (le_refl t) y (axis_tangent d y).path)))

theorem mean_identity (d : ℕ) (hν : Admissible (d+2) ν) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    meanSpeed (by omega) ν (axis d y) (endpoint d y) =
      (y-projection d) * meanSpeed (by omega) ν (tangentEdge d) (endpoint d y) := by
  rw [meanSpeed,meanSpeed,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hν.support] with t ht
  rw [axis_velocity d ht,edge_velocity d ht,radial_identity d ht _ hy.1 hy.2,mul_div_assoc]

theorem mean_foot (hd : 2 ≤ d) (hν : Admissible (d+2) ν) :
    meanSpeed (by omega) ν (tangentEdge d) (endpoint d (projection d)) < 0 := by
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have he := endpoint_ne d (show projection d ∈ Set.Ioo (0:ℝ) 1 from ⟨hp,by linarith⟩)
  refine negative_mean hν.nonzero (speed_integrable (by omega) hν (edge_tangent d) he) ?_
  filter_upwards [hν.support] with t ht
  rw [edge_velocity d ht]
  exact div_neg_of_neg_of_pos (finite_edge hd ht (le_refl t)) (factor_pos _ _ _)

theorem mean_endpoint (hd : 2 ≤ d) (hν : Admissible (d+2) ν) :
    ∃ y ∈ Set.Ioo (0:ℝ) 1, 0 < meanSpeed (by omega) ν (axis d y) (endpoint d y) := by
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have he := endpoint_ne d (show projection d ∈ Set.Ioo (0:ℝ) 1 from ⟨hp,by linarith⟩)
  have hc := (mean_cont (by omega) hν (edge_tangent d) he).comp
    ((endpoint_cont d).continuousAt (x := projection d))
  have hs := hc.eventually (gt_mem_nhds (mean_foot hd hν))
  obtain ⟨y,hy,hh⟩ := ((show ∀ᶠ v in 𝓝[<] (projection d), v ∈ Set.Ioo (0:ℝ) (projection d)
    from Ioo_mem_nhdsLT hp).and (hs.filter_mono nhdsWithin_le_nhds)).exists
  have hy' : y ∈ Set.Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans (by linarith)⟩
  refine ⟨y,hy',?_⟩
  rw [mean_identity d hν hy']
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hy.2) hh

end
end HeatKernel.FirstFoot.CommonRay
