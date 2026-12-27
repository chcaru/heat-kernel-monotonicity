/-
Intertwining on the regular torus, from second derivatives along
matrix exponentials. A cancellation of the denominator Laplacian
produces the exact scalar shift.
-/
import FirstFoot.GeometricOperator
import FirstFoot.GeometricMetric

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

variable {K : SU n → ℝ} {F : Mat n → ℂ}

theorem pair_lap (b : Fin n) (hF : Extension K F) (x : Vec n) (h : Regular (chart b x)) :
    pairPart F (point (chart b x)) = interaction b (angular b F) x := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have hi := mem_Ioi.mp hj
  have ho (c : ℂ) := rotation_square (c := c) b hF x hi.ne (h i j hi)
  rw [ho (c := 1) (by simp),ho (c := I) (by simp [← sq])]
  ring

theorem radial_identity_regular (b : Fin n) (hF : Extension K F) (x : Vec n)
    (h : Regular (chart b x)) :
    radial (fun y => angular b F y * den b y) x =
      laplace b F (point (chart b x)) * den b x := by
  rw [radial_product (angular_smooth b hF.smooth) (den_smooth b),den_radial,cross_den _ _ _ h,
    laplace,diagonal_lap b hF.smooth,pair_lap b hF x h]
  ring

theorem square_cont (hf : ContDiff ℝ 2 F) (X : Mat n) : Continuous (fun M => square F M X) := by
  have hu := hf.continuous_fderiv (by norm_num)
  have hv := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  simp_rw [square_eq hf,acceleration]
  exact ((hv.clm_apply (continuous_id.mul continuous_const)).clm_apply
    (continuous_id.mul continuous_const)).add
      (hu.clm_apply ((continuous_id.mul continuous_const).mul continuous_const))

theorem laplace_cont (b : Fin n) (hf : ContDiff ℝ 2 F) : Continuous (laplace b F) := by
  unfold laplace diagonalPart pairPart
  refine Continuous.add ?_ ?_
  · exact ((continuous_finsetSum _ fun i _ => square_cont hf _).sub
      ((square_cont hf _).div_const _)).div_const _
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((square_cont hf _).add (square_cont hf _)).div_const _

end
end HeatKernel.FirstFoot.Geometric
