/-
Real rotation matrices, their Frobenius metric and their skew tangent space, in arbitrary finite index sets.
-/
import PolarHeat.GrassmannClosed
import PolarHeat.AmbientInvolution

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type) := Matrix ι ι ℝ

abbrev SO (ι : Type) [Fintype ι] [DecidableEq ι] := ↥(specialOrthogonalGroup ι ℝ)

theorem frobenius_sq (A : Mat ι) : ‖A‖^2 = (A*Aᵀ).trace := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
  simp [trace, Matrix.mul_apply, sq]

abbrev euclidean {ι : Type} [Fintype ι] [DecidableEq ι] : InnerProductSpace ℝ (Mat ι) where
  inner A B := (A * Bᵀ).trace
  norm_sq_eq_re_inner := frobenius_sq
  conj_inner_symm A B := by
    change (B*Aᵀ).trace = (A*Bᵀ).trace
    rw [← trace_transpose,transpose_mul,transpose_transpose]
  add_left A B C := by
    change ((A+B)*Cᵀ).trace = _
    rw [Matrix.add_mul, trace_add]
  smul_left A B r := by
    change ((r • A) * Bᵀ).trace = r * (A*Bᵀ).trace
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul]

attribute [local instance] euclidean

def skew (ι : Type) : Submodule ℝ (Mat ι) where
  carrier := {A | Aᵀ = -A}
  zero_mem' := by simp
  add_mem' := by
    intro A B h g
    change Aᵀ = -A at h
    change Bᵀ = -B at g
    simp [h,g,add_comm]
  smul_mem' := by
    intro c A h
    change Aᵀ = -A at h
    simp [h]

abbrev Alg (ι : Type) := ↥(skew ι)

omit [Fintype ι] [DecidableEq ι] in
lemma skew_transpose (x : Alg ι) : x.valᵀ = -x.val := x.2

end
end PolarHeat.RotationGroup
