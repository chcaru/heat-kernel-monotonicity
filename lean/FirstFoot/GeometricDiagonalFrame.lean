/-
The diagonal part of reconstruction. The redundant coordinate is
zero and the rank-one subtraction inverts the Gram matrix on the
other n-1 coordinates.
-/
import FirstFoot.GeometricTangent
import FirstFoot.GeometricAngles

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Matrix

def axis (b : Fin n) : Vec n →ₗ[ℝ] Mat n where
  toFun v := generator (chart b v)
  map_add' v w := by
    have hv := chart_line b v w 1
    rw [one_smul,one_smul,add_comm (chart b w)] at hv
    rw [hv]
    simp only [generator,Pi.add_apply,Complex.ofReal_add,add_mul,← Matrix.diagonal_add]
  map_smul' a v := by
    have hv := chart_line b v 0 a
    simp only [add_zero,show chart b 0 = 0 from by ext i; simp [chart],zero_add] at hv
    rw [hv,generator_smul]
    rfl

theorem axis_eq (b : Fin n) (v : Vec n) : axis b v = generator (chart b v) := rfl

def project (b : Fin n) (X : Mat n) :=
  (1/(4*π^2):ℝ) • ((∑ i, pairing (axis b (Torus.unit i)) X • axis b (Torus.unit i)) -
    (1/(n:ℝ)) • (pairing (axis b 1) X • axis b 1))

variable {X : Mat n}

theorem Tangent.axis_arg (h : Tangent X) (b : Fin n) :
    (1/(4*π^2):ℝ) • ((∑ i, pairing (axis b (Torus.unit i)) X • Torus.unit i) -
      (1/(n:ℝ)) • (pairing (axis b 1) X • (1:Vec n))) =
        fun i => (X i i).im / (2*π) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (by have := b.isLt; omega : n ≠ 0)
  funext i
  simp only [axis_eq,pairing_unit,h.ones]
  simp [Finset.sum_apply,Torus.unit,Pi.single_apply,mul_ite]
  field_simp [hn,pi_ne_zero]
  ring

theorem Tangent.project_eq (h : Tangent X) (b : Fin n) :
    project b X = Matrix.diagonal (fun i => X i i) := by
  rw [project,show (∑ i, pairing (axis b (Torus.unit i)) X • axis b (Torus.unit i)) =
      axis b (∑ i, pairing (axis b (Torus.unit i)) X • Torus.unit i) by
      rw [map_sum]; simp only [map_smul],
    ← map_smul,← map_smul,← map_sub,← map_smul,h.axis_arg b,axis_eq,
    chart_fixed b (by rw [← Finset.sum_div,h.sum,zero_div]),generator]
  congr 1
  funext i
  have he : (((X i i).im / (2*π) : ℝ) : ℂ) * (2*(π:ℂ)) = ((X i i).im:ℂ) := by
    push_cast
    exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))
  rw [← mul_assoc,he]
  apply Complex.ext <;> simp [h.diag]

end
end HeatKernel.FirstFoot.Geometric
