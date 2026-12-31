/-
The diagonal skew matrices commute and rotate each real root plane with its exact frequency.
-/
import PolarHeat.SevenGenerators

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open Matrix RotationGroup
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance] RotationGroup.euclidean

lemma H_commute (a : Fin 7 → V) (t s) : Commute (H a t) (H a s) := by
  change _ * _ = _ * _
  rw [H,H,im_im,im_im,diagOp,diagOp,Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  simp [mul_comm]

lemma H_P (a : Fin 7 → V) (t x) : ⁅H a t,P a x⁆ = ⟪x,t⟫ • Q a x := by
  rw [H,P,Q,comm_ir,Bracket.add_right,diag_jump,diag_jump,inner_neg_left,neg_smul,
    ← sub_eq_add_neg,← smul_sub,map_smul]

lemma H_Q (a : Fin 7 → V) (t x) : ⁅H a t,Q a x⁆ = -(⟪x,t⟫ • P a x) := by
  rw [H,P,Q,comm_ii,sub_eq_add_neg,Bracket.add_right,Bracket.neg_right,
    diag_jump,diag_jump,inner_neg_left,neg_smul,neg_neg,← smul_add,map_smul]

lemma H_H (a : Fin 7 → V) (t s) : ⁅H a t,H a s⁆ = 0 := by
  rw [Ring.lie_def,(H_commute a t s).eq,sub_self]

end
end PolarHeat.Seven
