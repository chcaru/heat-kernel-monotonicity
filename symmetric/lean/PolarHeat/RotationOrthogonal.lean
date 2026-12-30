/-
Orthogonality and behavior under reversal of the orientation.
-/
import PolarHeat.RotationSchur
import PolarHeat.RotationMoments

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

attribute [local instance] frobenius

variable {A B : Frame}

open Module

theorem P_U (A : Frame) (k : Stiefel B) (h : Stiefel A) :
    ∫ g : SO, P (g.val * A) B * U (g.val * A) B ∂probability = 0 := by
  have hd : finrank ℝ W = 84 := by
    rw [(WithLp.linearEquiv 2 ℝ (J → ℝ)).finrank_eq,wedge_dimension]
  have lt : finrank ℝ (↥zeroTrace) < finrank ℝ W := by rw [trace_dimension,hd]; decide
  have he (g : SO) : P (g.val * A) B = ⟪(wedgeOrbit A).f g,plucker B⟫ := (inner_plucker _ _).symm
  have hf (g : SO) : U (g.val * A) B = ⟪(projectorOrbit h).f g,component k⟫ / 2 :=
    congrArg (· / 2) (inner_component (h.transform g) k).symm
  simp_rw [he,hf,← mul_div_assoc]
  rw [integral_div,(wedgeOrbit A).orthogonal (projectorOrbit h) lt,zero_div]

theorem Stiefel.reverse (h : Stiefel A) : Stiefel (-A) := by
  unfold Stiefel
  rw [transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,h]

theorem reversal (A B : Frame) : P (-A) B = -P A B ∧ U (-A) B = U A B := by
  unfold P U project
  rw [transpose_neg,Matrix.neg_mul,det_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  norm_num [Three]

end
end PolarHeat.Grassmann
