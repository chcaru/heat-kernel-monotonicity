/-
The operator is the sum of exponential second derivatives along
any orthonormal basis for the negative-trace metric. In fact a
resolution of the identity is enough.
-/
import FirstFoot.GeometricContraction
import FirstFoot.GeometricOperator

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

def quadratic (G : Mat n → ℂ) (M : Mat n) : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun X Y : Mat n =>
    fderiv ℝ (fderiv ℝ G) M (M*X) (M*Y) + fderiv ℝ G M (M*X*Y))
    (by
      intro X Y Z
      simp only [mul_add,add_mul,map_add,add_apply]
      abel)
    (by
      intro c X Y
      simp only [mul_smul_comm,smul_mul_assoc,map_smul,smul_apply,smul_add])
    (by
      intro X Y Z
      simp only [mul_add,map_add]
      abel)
    (by
      intro c X Y
      simp only [mul_smul_comm,map_smul,smul_add])

theorem laplace_contract (b : Fin n) (G : Mat n → ℂ) (M : Mat n) :
    laplace b G M = contract b (square G M) := by
  simp only [laplace,diagonalPart,pairPart,contract,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    axis_eq,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,div_eq_inv_mul,mul_one]

theorem Frame.laplace {ι : Type} [Fintype ι] {B : ι → Mat n} (h : Frame B)
    (b : Fin n) {G : Mat n → ℂ} (hg : ContDiff ℝ 2 G) (M : Mat n) :
    laplace b G M = ∑ i, square G M (B i) := by
  have he : square G M = fun X => quadratic G M X X := funext fun X => square_eq hg M X
  rw [laplace_contract,he]
  exact h.contract_eq b (quadratic G M)

end
end HeatKernel.FirstFoot.Geometric
