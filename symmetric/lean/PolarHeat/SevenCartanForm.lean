/-
The trace form on a root and the torus by invariance under one compact generator.
-/
import PolarHeat.SevenNormalizer
import PolarHeat.RotationSkewAction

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

lemma diagonal_bracket (g : Diagram 1 a) (hx : x ∈ roots a) :
    ⁅P a x,Q a x⁆ = H a x + H a x := by
  rw [P,Q,H,comm_ri,Bracket.add_left,sub_eq_add_neg,Bracket.add_right,Bracket.add_right,
    Bracket.neg_right,Bracket.neg_right,Bracket.flip (jump a (-x)) (jump a x),
    jump_opposite g hx]
  simp [Ring.lie_def]

def coefficient (a : Fin 7 → V) (x : V) : ℝ := ‖Q a x‖^2 / 2

lemma root_form (g : Diagram 1 a) (hx : x ∈ roots a) (t : V) :
    ⟪H a x,H a t⟫ = coefficient a x * ⟪x,t⟫ := by
  have h := action_skew (ι := Index a) ⟨_,P_skew g hx⟩ (Q a x) (H a t)
  change ⟪⁅P a x,Q a x⁆,H a t⟫ = -⟪Q a x,⁅P a x,H a t⁆⟫ at h
  rw [diagonal_bracket g hx,inner_add_left,Bracket.flip (P a x),H_P,inner_neg_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  unfold coefficient
  linarith

end
end PolarHeat.Seven
