/-
A monic Newton basis in descending order. The same row operations
compute the signed dimension and the confluent Weyl denominator.
-/
import FirstFoot.WeylAlternating
import Mathlib.Algebra.Polynomial.Roots

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

open Polynomial

def poly (z : Fin n → ℂ) (i : Fin n) := ∏ l ∈ Ioi i, (X - C (z l))

def basis (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (poly z i).coeff (consecutive n j)

theorem poly_degree (z : Fin n → ℂ) (i : Fin n) :
    (poly z i).natDegree = consecutive n i := by
  rw [poly,natDegree_prod_of_monic (h := fun j _ => monic_X_sub_C (z j))]
  simp [consecutive]

theorem det_basis (z : Fin n → ℂ) : (basis z).det = 1 := by
  have he (i : Fin n) : basis z i i = 1 := by
    rw [basis,Matrix.of_apply,← poly_degree]
    exact (monic_prod_X_sub_C z (Ioi i)).coeff_natDegree
  have h : (basis z).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    rw [basis,Matrix.of_apply]
    apply coeff_eq_zero_of_natDegree_lt
    rw [poly_degree]
    unfold consecutive
    omega
  rw [Matrix.det_of_upperTriangular h]
  simp [he]

theorem poly_eval (z : Fin n → ℂ) (i : Fin n) (x : ℂ) :
    ∑ j, basis z i j * x^(consecutive n j) = ∏ l ∈ Ioi i, (x - z l) := by
  let f := fun k => (poly z i).coeff k * x^k
  change ∑ j, f (consecutive n j) = _
  have hd : (poly z i).natDegree < n := by rw [poly_degree]; unfold consecutive; omega
  rw [DualHeat.reverse_sum_c]
  change ∑ k ∈ range n, (poly z i).coeff k * x^k = _
  rw [← eval_eq_sum_range' hd,poly,eval_prod]
  simp

theorem vandermonde_product (m : Fin n → ℤ) :
    vandermonde m = ∏ i, ∏ j ∈ Ioi i, ((m i:ℂ)-m j) := by
  let z := fun i => (m i:ℂ)
  let A := Matrix.of fun (i j : Fin n) => z j^(consecutive n i)
  have he (i j : Fin n) : (basis z * A) i j = ∏ l ∈ Ioi i, (z j-z l) := by
    rw [Matrix.mul_apply]
    exact poly_eval z i (z j)
  change A.det = _
  rw [← one_mul A.det,← det_basis z,← Matrix.det_mul,Matrix.det_of_lowerTriangular _]
  · exact prod_congr rfl fun i _ => he i i
  intro i j hij
  change i < j at hij
  rw [he]
  exact prod_eq_zero (mem_Ioi.mpr hij) (sub_self _)

end
end HeatKernel.FirstFoot.Weyl
