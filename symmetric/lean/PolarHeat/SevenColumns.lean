/-
Each complex weight coordinate is a real rotation plane for the toral exponential.
-/
import PolarHeat.SevenSpanning
import PolarHeat.LeftRotation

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

lemma columns (a : Fin 7 → V) (t : V) (i : Node a) (d : Index a) :
    H a t * single (.inl i) d 1 = ⟪t,i.val⟫ • single (.inr i) d 1 ∧
    H a t * single (.inr i) d 1 = -(⟪t,i.val⟫ • single (.inl i) d 1) := by
  constructor <;> ext (j|j) k <;> by_cases h : k = d
  all_goals try rw [mul_single_apply_of_ne _ _ _ _ _ h]; simp [Ne.symm h]
  all_goals subst k; rw [mul_single_apply_same]; simp [H,im,diagOp,single_apply,Matrix.diagonal_apply,eq_comm]
  all_goals split <;> simp_all

lemma weight_cos (a : Fin 7 → V) (t : V) (i : Node a)
    (h : NormedSpace.exp (H a t) = 1) : Real.cos ⟪t,i.val⟫ = 1 := by
  let d : Index a := .inl i
  obtain ⟨hb,hc⟩ := columns a t i d
  have e := MatrixFlow.left_plane hb hc
  rw [h,Matrix.one_mul] at e
  simpa [d,single_apply] using congrArg (fun A => A d d) e.symm

end
end PolarHeat.Seven
