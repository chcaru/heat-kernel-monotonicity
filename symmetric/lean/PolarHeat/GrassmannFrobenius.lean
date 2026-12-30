/-
The real Frobenius inner product, compatible with Mathlib’s matrix norm.
-/
import PolarHeat.TraceFree
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.Basic

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

theorem frobenius_square (A : G) : ‖A‖^2 = (A*Aᵀ).trace := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
  simp [trace, Matrix.mul_apply, sq]

abbrev frobenius : InnerProductSpace ℝ G where
  inner A B := (A * Bᵀ).trace
  norm_sq_eq_re_inner := frobenius_square
  conj_inner_symm A B := by
    change (B*Aᵀ).trace = (A*Bᵀ).trace
    rw [← trace_transpose,transpose_mul,transpose_transpose]
  add_left A B C := by
    change ((A+B)*Cᵀ).trace = _
    rw [Matrix.add_mul, trace_add]
  smul_left A B r := by
    change ((r • A) * Bᵀ).trace = r * (A*Bᵀ).trace
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul]

end
end PolarHeat.Grassmann
