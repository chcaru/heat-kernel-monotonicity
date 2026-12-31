/-
Skew generators of the compact real form in the realification of the minuscule representation.
-/
import PolarHeat.SevenBlockProducts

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

abbrev Index (a : Fin 7 → V) := Double (Node a)
abbrev M (a : Fin 7 → V) := Mat (Index a)

def H (a : Fin 7 → V) (t : V) : M a := im _ (diagOp a t)
def P (a : Fin 7 → V) (x : V) : M a := re _ (jump a x + jump a (-x))
def Q (a : Fin 7 → V) (x : V) : M a := im _ (jump a x - jump a (-x))

lemma H_neg (a : Fin 7 → V) (x) : H a (-x) = -H a x := by
  rw [H,H,← map_neg]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [diagOp,h]

lemma P_neg (a : Fin 7 → V) (x) : P a (-x) = P a x := by
  rw [P,P,neg_neg,add_comm]

lemma Q_neg (a : Fin 7 → V) (x) : Q a (-x) = -Q a x := by
  rw [Q,Q,neg_neg,← map_neg,neg_sub]

lemma H_skew (a : Fin 7 → V) (t) : (H a t)ᵀ = -H a t := by
  rw [H,im_t,diagOp,diagonal_transpose]

lemma P_skew (g : Diagram 1 a) (hx : x ∈ roots a) : (P a x)ᵀ = -P a x := by
  rw [P,re_t,transpose_add,jump_t g hx,jump_t g (root_neg hx),neg_neg,← map_neg]
  congr 1
  abel

lemma Q_skew (g : Diagram 1 a) (hx : x ∈ roots a) : (Q a x)ᵀ = -Q a x := by
  rw [Q,im_t,transpose_sub,jump_t g hx,jump_t g (root_neg hx),neg_neg,neg_sub_neg]

end
end PolarHeat.Seven
