/-
The distinguished coweight exponentiates to minus the identity matrix.
-/
import PolarHeat.SevenHalfTurns
import PolarHeat.ScalarBlocks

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

theorem central_sign (g : Diagram 1 a) :
    NormedSpace.exp (flat g (base (axes a))).val = -1 := by
  rw [flat_val]
  apply unit_test
  intro d
  rw [Matrix.neg_mul,Matrix.one_mul]
  cases d with
  | inl i =>
    obtain ⟨hb,hc⟩ := columns a ((scale a)⁻¹ • base (axes a)) i (.inl i)
    rw [unitM,MatrixFlow.left_plane hb hc,(base_turn g i).1,(base_turn g i).2,
      neg_one_smul,zero_smul,add_zero]
  | inr i =>
    obtain ⟨hb,hc⟩ := columns a ((scale a)⁻¹ • base (axes a)) i (.inr i)
    rw [← smul_neg] at hc
    rw [unitM,MatrixFlow.left_plane hc (by rw [Matrix.mul_neg,hb]),(base_turn g i).1,
      (base_turn g i).2,neg_one_smul,zero_smul,add_zero]

lemma base_out (g : Diagram 1 a) :
    NormedSpace.exp (flat g (base (axes a))).val ≠ 1 := by
  intro h
  obtain ⟨hc,-⟩ := base_turn g ⟨_,base_mem a⟩
  rw [flat_val] at h
  rw [weight_cos a _ _ h] at hc
  norm_num at hc

end
end PolarHeat.Seven
