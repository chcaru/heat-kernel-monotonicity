/-
The off-diagonal matrix units are mutually orthogonal, with squared Frobenius norm two.
-/
import PolarHeat.GrassmannTwist

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

lemma dot_single {ι : Type} [Fintype ι] [DecidableEq ι] (A : Mat ι) (i j : ι) :
    ⟪A,single i j 1⟫ = A i j := by
  simp [dot,trace,diag_apply,Matrix.mul_apply,single_apply,ite_and]

theorem dot_basis (X : Tangent s) (p : Row s) (i : Fin 3) :
    ⟪embed s X,basisVector p i⟫ = 2 * X p i := by
  change ⟪(embed s X).val,(basisVector p i).val⟫ = _
  rw [embed_val,basisVector_val,horizontal,turn,inner_sub_right,dot_single,dot_single]
  simp [block,two_mul]

theorem unit_dot (p q : Row s) (i j : Fin 3) :
    ⟪basisVector p i,basisVector q j⟫ = if p=q ∧ i=j then 2 else 0 := by
  rw [dot_basis]
  simp [single_apply]

theorem basis_norm (p : Row s) (i : Fin 3) : ‖basisVector p i‖^2 = 2 := by
  rw [← real_inner_self_eq_norm_sq,unit_dot,if_pos ⟨rfl,rfl⟩]

end
end PolarHeat.ThreePlane
