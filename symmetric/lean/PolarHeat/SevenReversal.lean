/-
The signed weight reversal interchanges the two orientations of every raising operator.
-/
import PolarHeat.SevenTwist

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

lemma twist_mul (g : Diagram 1 a) (B : Mat (Node a)) (i j : Node a) :
    (twist a * B) i j = phase a (-i.val) * B (flip g i) j := by
  rw [Matrix.mul_apply,sum_eq_single (flip g i)]
  · simp [twist,flip]
  · intro k _ hk
    have h : i.val ≠ -k.val := fun e => hk (Subtype.ext (by simp [flip,e]))
    simp [twist,h]
  simp

lemma mul_twist (g : Diagram 1 a) (B : Mat (Node a)) (i j : Node a) :
    (B * twist a) i j = B i (flip g j) * phase a j.val := by
  rw [Matrix.mul_apply,sum_eq_single (flip g j)]
  · simp [twist,flip]
  · intro k _ hk
    have h : k.val ≠ -j.val := fun e => hk (Subtype.ext e)
    simp [twist,h]
  simp

lemma twist_jump (g : Diagram 1 a) (hx : x ∈ roots a) :
    twist a * jump a x = jump a (-x) * twist a := by
  ext i j
  rw [twist_mul g,mul_twist g,jump_entry,jump_entry]
  simp only [flip,← neg_add,← neg_eq_iff_eq_neg]
  split
  next he =>
    rw [he,phase_move g hx j.property,endpoint_sign g hx j.property]
    ring
  simp

lemma twist_diag (_g : Diagram 1 a) (t) :
    twist a * diagOp a t = -(diagOp a t * twist a) := by
  ext i j
  rw [diagOp,neg_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,twist,of_apply]
  split
  next h => rw [h,inner_neg_right];ring
  ring

end
end PolarHeat.Seven
