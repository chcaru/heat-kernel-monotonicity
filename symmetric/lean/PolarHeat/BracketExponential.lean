/-
Differentiate equivariance of the matrix exponential. This computes its derivative on commutator directions.
-/
import PolarHeat.AdjointRotation

open Filter NormedSpace
open scoped Topology ContDiff

namespace PolarHeat.MatrixFlow
noncomputable section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable {A B C : R} {r : ℝ}

lemma exp_conjugation (A B : R) (t : ℝ) :
    exp (flow B t * A * flow B (-t)) = flow B t * exp A * flow B (-t) := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ R
  have h : SemiconjBy (flow B t) A (flow B t * A * flow B (-t)) := by
    rw [SemiconjBy,mul_assoc _ (flow B (-t)),reverse',mul_one]
  rw [h.exp_right.eq,mul_assoc _ (flow B t),reverse,mul_one]

lemma d_bracket (B A : R) :
    HasDerivAt (fun t => flow B t * A * flow B (-t)) ⁅B,A⁆ 0 := by
  simpa [Pi.mul_def,sub_eq_add_neg,Ring.lie_def] using ((init B).mul_const A).mul (neg_init B)

lemma exp_bracket (B A : R) :
    fderiv ℝ NormedSpace.exp A ⁅B,A⁆ = ⁅B,exp A⁆ := by
  have h := (smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (d_bracket B A)
  simp only [Function.comp_def,exp_conjugation,start,neg_zero,mul_one,one_mul] at h
  exact h.unique (d_bracket B (exp A))

end
end PolarHeat.MatrixFlow
