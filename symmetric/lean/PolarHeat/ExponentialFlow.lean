/-
Smooth matrix flows, composition and tangent vectors.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import PolarHeat.OperatorEuler

open Filter NormedSpace
open scoped Topology ContDiff

namespace PolarHeat.MatrixFlow
noncomputable section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

def flow (A : R) (t : ℝ) := exp (t • A)

theorem smooth : ContDiff ℝ ∞ (exp : R → R) := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => (exp_analytic x).contDiffAt

omit [CompleteSpace R] in
@[simp] theorem start (A : R) : flow A 0 = 1 := by simp [flow]

omit [CompleteSpace R] in
@[simp] theorem finish (A : R) : flow A 1 = exp A := by simp [flow]

omit [CompleteSpace R] in
theorem scale (A : R) (s t : ℝ) : flow (s • A) t = flow A (t*s) := by
  rw [flow,flow,smul_smul]

theorem product (A : R) (s t : ℝ) : flow A (s+t) = flow A s * flow A t := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ R
  rw [flow,add_smul]
  exact exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)

@[simp] theorem reverse (A : R) (s : ℝ) : flow A s * flow A (-s) = 1 := by
  rw [← product,add_neg_cancel,start]

@[simp] theorem reverse' (A : R) (s : ℝ) : flow A (-s) * flow A s = 1 := by
  rw [← product,neg_add_cancel,start]

theorem tangent (A : R) (t : ℝ) : HasDerivAt (flow A) (flow A t * A) t :=
  hasDerivAt_exp_smul_const _ _

theorem init (A : R) : HasDerivAt (flow A) A 0 := by simpa using tangent A 0

theorem neg_init (A : R) : HasDerivAt (fun t => flow A (-t)) (-A) 0 := by
  simpa [Function.comp_def] using (init A).scomp_of_eq (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg (neg_zero.symm)

end
end PolarHeat.MatrixFlow
