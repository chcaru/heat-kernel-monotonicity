/-
Joint continuity of the radial acceleration in the edge point
and the distance parameter, with physical time fixed.
-/
import FootCurvature.Wall
import CommonRay.FarCurvature

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians

variable {d : ℕ} {t T y r : ℝ}

theorem continuous_bend (d : ℕ) (ht : 0 < t) :
    Continuous (fun z : ℝ × ℝ => bend d t z.1 z.2) := by
  have hp : 0 < d+2 := by omega
  have hf := (extend hp ht).smooth
  have hu := hf.continuous_fderiv (by norm_num)
  have hv := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hg := continuous_subtype_val.comp (onAxis_cont d)
  have hX := (axis_cont d).comp (continuous_fst (Y := ℝ))
  have hm := hg.mul hX
  simp only [bend,bending,square_eq hf,acceleration]
  exact Complex.continuous_re.comp
    ((((hv.comp hg).clm_apply hm).clm_apply hm).add
      ((hu.comp hg).clm_apply (hm.mul hX)))

theorem continuous_edge (d : ℕ) (ht : 0 < t) : Continuous (edgeSlope d t) := by
  have hp : 0 < d+2 := by omega
  have hf := (extend hp ht).smooth.continuous_fderiv (by norm_num)
  have hg := continuous_subtype_val.comp (endpoint_cont d)
  exact Complex.continuous_re.comp ((hf.comp hg).clm_apply (hg.mul continuous_const))

end
end HeatKernel.FirstFoot.FootCurvature
