/-
The exponential of the infinitesimal commutator is conjugation by the exponential.
-/
import PolarHeat.LogCentralizers

open Filter NormedSpace
open scoped Topology ContDiff

namespace PolarHeat.MatrixFlow
noncomputable section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable {A B C : R} {r : ℝ}

def commutator (R : Type) [NormedRing R] [NormedAlgebra ℝ R] : R →L[ℝ] R →L[ℝ] R :=
  (ContinuousLinearMap.mul ℝ R) - (ContinuousLinearMap.mul ℝ R).flip

omit [CompleteSpace R] in
lemma commutator_apply (A B : R) : commutator R A B = ⁅A,B⁆ := by rw [Ring.lie_def]; rfl

omit [CompleteSpace R] in
lemma flow_commute (A : R) (t : ℝ) : Commute (flow A t) A :=
  ((Commute.refl A).smul_left t).exp_left

theorem exp_commutator (A B : R) :
    (exp (commutator R A)) B = exp A * B * exp (-A) := by
  let L := commutator R A
  let f : ℝ → R := fun t => flow L t B
  have ht (t : ℝ) : HasDerivAt f ⁅A,f t⁆ t := by
    have h := (tangent L t).clm_apply (hasDerivAt_const t B)
    have hc := flow_commute L t
    rw [hc.eq,map_zero,add_zero] at h
    rw [← commutator_apply]
    exact h
  have he := (adjoint_eq ht 1).symm
  unfold f at he
  rw [start,one_apply_eq_self] at he
  simpa [L,flow] using! he

end
end PolarHeat.MatrixFlow
