/-
On a commutator the centered derivative is the difference of the two opposite adjoint actions.
-/
import PolarHeat.CenteredDifferential

open Filter NormedSpace
open scoped Topology ContDiff

namespace PolarHeat.MatrixFlow
noncomputable section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable {A B C : R} {r : ℝ}

lemma middle_bracket (A C : R) :
    middle A ⁅C,A⁆ = flow A (-(1/2)) * C * flow A (1/2) -
      flow A (1/2) * C * flow A (-(1/2)) := by
  rw [middle_eq,exp_bracket,Ring.lie_def,← finish,mul_sub,sub_mul,
    ← mul_assoc, mul_assoc (flow A (-(1/2)) * C),← product,← mul_assoc _ (flow A 1) C,← product,
    show (1:ℝ) + -(1/2) = 1/2 by norm_num,show -(1/2:ℝ) + 1 = 1/2 by norm_num]

lemma middle_plane_aux (hb : ⁅A,B⁆ = r • C) (hc : ⁅A,C⁆ = -(r • B)) :
    r • middle A B = (2 * Real.sin (r/2)) • B := by
  have he := middle_bracket A C
  have h₁ : ⁅A,C⁆ = r • (-B) := by rw [hc,smul_neg]
  have h₂ : ⁅A,-B⁆ = -(r • C) := by rw [Bracket.neg_right,hb]
  have h := plane h₁ h₂ (-(1/2))
  rw [neg_neg] at h
  rw [Bracket.flip C A,hc,neg_neg,map_smul,h,plane h₁ h₂,
    show (1/2:ℝ)*r=r/2 by ring,neg_mul,show (1/2:ℝ)*r=r/2 by ring,
    Real.cos_neg,Real.sin_neg] at he
  rw [he];module

end
end PolarHeat.MatrixFlow
