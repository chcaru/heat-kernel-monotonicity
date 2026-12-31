/-
Read the three two-plane rotations and the fixed residual space directly in the matrix exponential.
-/
import PolarHeat.GrassmannFlatCoordinates

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

open CartanMatrix MatrixFlow

lemma matrix_exp (A : Full s) :
    oper (Index s) (exp A) = flow (oper (Index s) A) 1 := by
  rw [finish]
  exact NormedSpace.map_exp (oper (Index s))
    (oper (Index s)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional _

variable (x : plane s)

theorem first (i : Fin 3) :
    oper (Index s) (exp x.val.val) (unit (top s i)) =
      cos (angle x i) • unit (top s i) + sin (angle x i) • unit (bottom s i) := by
  rw [matrix_exp,as_block x,rotate_vectors (act_top ..) (act_bottom ..),one_mul]

theorem second (i : Fin 3) :
    oper (Index s) (exp x.val.val) (unit (bottom s i)) =
      cos (angle x i) • unit (bottom s i) - sin (angle x i) • unit (top s i) := by
  have hu := act_bottom s (angle x) i
  rw [← _root_.neg_smul] at hu
  have hv : oper (Index s) (block (axes s (angle x))) (unit (top s i)) =
      -((-angle x i) • unit (bottom s i)) := by rw [act_top,_root_.neg_smul,neg_neg]
  rw [matrix_exp,as_block x,rotate_vectors hu hv,one_mul,cos_neg,sin_neg,_root_.neg_smul,sub_eq_add_neg]

theorem fixed (j : Fin s) :
    let b := unit (Sum.inr (.inr j) : Index s)
    oper (Index s) (exp x.val.val) b = b := by
  intro b
  have he : oper (Index s) x.val.val b = 0 := by
    ext (i|p) <;> rw [as_block x,oper_apply] <;> simp [block,axes]
  rw [matrix_exp]
  exact flow_solution _ (fun _ => b) (fun t => he.symm ▸ hasDerivAt_const t b) 1

end Flat

end
end PolarHeat.ThreePlane
