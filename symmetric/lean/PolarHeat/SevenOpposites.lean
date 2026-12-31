/-
The commutator for opposite roots is the negative diagonal weight operator.
-/
import PolarHeat.SevenBrackets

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

lemma jump_zero (a : Fin 7 → V) : jump a 0 = 1 := by
  ext i j
  rw [jump_entry,add_zero,Matrix.one_apply]
  have h : i.val = j.val ↔ i = j := Subtype.val_inj
  have hr : row a 0 = 0 := by ext k; simp [row]
  simp [eps,hr,pairing,h]

lemma jump_opposite (g : Diagram 1 a) (hx : x ∈ roots a) :
    ⁅jump a x,jump a (-x)⁆ = -diagOp a x := by
  ext i j
  rw [Ring.lie_def,Matrix.sub_apply,double_jump g hx (root_neg hx),double_jump g (root_neg hx) hx,
    add_neg_cancel,neg_add_cancel,jump_zero,Matrix.one_apply,neg_apply,diagOp,
    Matrix.diagonal_apply]
  by_cases h : i = j
  · subst i
    rw [← sub_eq_add_neg,node_sub g hx j.property,node_add g hx j.property,
      eps_neg_right g (root_lattice hx),eps_neg_left g (root_lattice hx),eps_self g hx]
    rcases minuscule g hx j.property with e|e|e <;> norm_num [e]
  simp [h]

lemma diag_jump (a : Fin 7 → V) (v x : V) :
    ⁅diagOp a v,jump a x⁆ = ⟪x,v⟫ • jump a x := by
  ext i j
  rw [Ring.lie_def,Matrix.sub_apply,diagOp,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.smul_apply,smul_eq_mul,jump_entry]
  split
  next e => rw [e,inner_add_right,real_inner_comm x v];ring
  ring

end
end PolarHeat.Seven
