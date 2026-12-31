/-
Commuting with every weight operator forces diagonality, and a nonzero edge forces equal diagonal entries.
-/
import PolarHeat.ComplexCommutant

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

lemma comm_diagonal {A : Mat (Node a)} (h : ∀ v, Commute A (diagOp a v)) :
    A = Matrix.diagonal (fun i => A i i) := by
  ext i j
  by_cases e : i = j
  · simp [e]
  rw [Matrix.diagonal_apply_ne _ e]
  have ht := congrArg (fun Z => Z i j) (h (i.val-j.val)).eq
  simp only [diagOp,Matrix.mul_diagonal,Matrix.diagonal_mul] at ht
  by_contra g
  have he : ⟪i.val-j.val,j.val⟫ = ⟪i.val-j.val,i.val⟫ :=
    mul_left_cancel₀ g (ht.trans (mul_comm _ _))
  have hz : ⟪i.val-j.val,i.val-j.val⟫ = 0 := by rw [inner_sub_right,he,sub_self]
  exact e (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hz)))

lemma along_edge {d : Node a → ℝ} (h : ∀ x ∈ roots a,
    Commute (Matrix.diagonal d) (jump a x + jump a (-x))) (g : Diagram 1 a)
    (hx : x ∈ roots a) {i j : Node a} (he : i.val = j.val+x) : d i = d j := by
  have t := congrArg (fun Z => Z i j) (h x hx).eq
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.add_apply] at t
  have hn : i.val ≠ j.val+ -x := by
    intro f
    have t₁ := (node_add g hx j.property).mp (he ▸ i.property)
    have t₂ := (node_add g (root_neg hx) j.property).mp (f ▸ i.property)
    rw [inner_neg_left,t₁] at t₂
    norm_num at t₂
  rw [jump_entry _ i j,jump_entry _ i j,if_pos he,if_neg hn,add_zero,mul_comm _ (d j)] at t
  exact mul_right_cancel₀ (eps_ne _ _ _) t

end
end PolarHeat.Seven
