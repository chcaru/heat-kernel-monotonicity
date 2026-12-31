/-
Composition factors through the unique possible middle weight, with the triangular sign.
-/
import PolarHeat.SevenShift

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

lemma times_jump (A : Mat (Node a)) (x : V) (i j : Node a)
    (h : j.val + x ∈ nodes a) : (A * jump a x) i j =
      A i ⟨j.val+x,h⟩ * eps a x (j.val - base a) := by
  rw [Matrix.mul_apply,sum_eq_single (⟨j.val+x,h⟩ : Node a)]
  · rw [jump_entry,if_pos rfl]
  · intro k _ hk
    rw [jump_entry,if_neg (fun e => hk (Subtype.ext e)),mul_zero]
  simp

lemma no_jump (A : Mat (Node a)) (x : V) (i j : Node a)
    (h : j.val + x ∉ nodes a) : (A * jump a x) i j = 0 := by
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  rw [jump_entry,if_neg (fun e : k.val = j.val+x => h (e ▸ k.property)),mul_zero]

lemma double_jump (g : Diagram 1 a) (hx : x ∈ roots a) (hy : y ∈ roots a)
    (i j : Node a) : (jump a x * jump a y) i j =
      if j.val+y ∈ nodes a then eps a x y * jump a (x+y) i j else 0 := by
  split
  next h =>
    rw [times_jump _ _ _ _ h,jump_entry,jump_entry]
    change (if i.val = j.val+y+x then eps a x (j.val+y-base a) else 0) * _ = _
    rw [add_assoc,add_comm y x]
    split
    · rw [add_sub_right_comm,eps_add_right g (node_diff g j.property) (root_lattice hy),
        eps_add_left g (root_lattice hx) (root_lattice hy)]
      ring
    rw [mul_zero,zero_mul]
  exact no_jump _ _ _ _ ‹_›

end
end PolarHeat.Seven
