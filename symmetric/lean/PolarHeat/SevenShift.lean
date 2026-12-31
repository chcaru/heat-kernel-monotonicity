/-
Real weight and root operators on the 56 vertices. Each raising matrix has at most one occupied position in any column.
-/
import PolarHeat.SevenParity
import PolarHeat.BladePairing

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

def diagOp (a : Fin 7 → V) (x : V) : Mat (Node a) :=
  Matrix.diagonal fun j => ⟪x,(j : V)⟫

def jump (a : Fin 7 → V) (x : V) : Mat (Node a) :=
  Matrix.of fun i j => if i.val = j.val + x then eps a x (j.val - base a) else 0

lemma jump_entry (x : V) (i j : Node a) : jump a x i j =
    if i.val = j.val + x then eps a x (j.val - base a) else 0 := rfl

lemma jump_ne (i j : Node a) (h : i.val = j.val + x) : jump a x i j ≠ 0 := by
  rw [jump_entry,if_pos h]
  exact eps_ne _ _ _

lemma jump_nonzero (g : Diagram 1 a) (hx : x ∈ roots a) : jump a x ≠ 0 := by
  intro e
  obtain ⟨y,hy,h⟩ := has_edge g hx
  apply jump_ne ⟨y+x,(node_add g hx hy).mpr h⟩ ⟨y,hy⟩ (x := x) rfl
  rw [e]
  rfl

lemma jump_t (g : Diagram 1 a) (hx : x ∈ roots a) :
    (jump a x)ᵀ = -jump a (-x) := by
  ext i j
  rw [transpose_apply,neg_apply,jump_entry,jump_entry,← sub_eq_add_neg,eq_sub_iff_add_eq]
  by_cases h : j.val = i.val + x
  · rw [if_pos h,if_pos h.symm,eps_neg_left g (root_lattice hx),h,add_sub_right_comm,
      eps_add_right g (node_diff g i.property) (root_lattice hx),eps_self g hx]
    ring
  rw [if_neg h,if_neg (Ne.symm h),neg_zero]

end
end PolarHeat.Seven
