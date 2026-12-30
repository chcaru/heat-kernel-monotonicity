/-
Identify the two normalized Grassmannian coefficients with the polar trigonometric polynomials.
-/
import PolarHeat.GrassmannLattice
import PolarHeat.TieTests

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

open ClassicalType ClassicalType.Band PDE

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : Fin (2+1) → V} {r : ℝ} {v w : V}

theorem P_product (x : Three → ℝ) : P (axes x) (axes 0) =
    spin (π*x 0) (π*x 1) (π*x 2) := by
  rw [P,overlap,det_diagonal,Fin.prod_univ_three]
  simp only [Pi.zero_apply,sub_zero,spin]

theorem U_sum (x : Three → ℝ) : U (axes x) (axes 0) =
    ((∑ i, cos (π*x i)^2) - 1)/2 := by
  rw [U,recombine,overlap,diagonal_transpose,diagonal_mul_diagonal]
  simp [trace,sq]

theorem terms (v : V) :
    P (axes (entry r f v)) (axes 0) =
      Band.product (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) v ∧
    U (axes (entry r f v)) (axes 0) =
      unitVector (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) v := by
  refine ⟨P_product _,?_⟩
  rw [U_sum,Fin.sum_univ_three]
  simp only [unitVector,Pi.smul_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul,
    Band.vector,sig,Band.Z,Band.angle,entry,Real.cos_two_mul]
  ring

end
end PolarHeat.Grassmann
