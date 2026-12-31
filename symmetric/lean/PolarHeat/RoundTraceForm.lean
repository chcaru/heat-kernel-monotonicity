/-
The ordinary operator trace as a sum over orthonormal coordinates.
-/
import PolarHeat.RoundLowSpaces
import Mathlib.LinearAlgebra.Trace

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {u v w : V}

open InnerProductSpace
open scoped Laplacian
variable (A : V →L[ℝ] V)

def tr (A : V →L[ℝ] V) := LinearMap.trace ℝ V A.toLinearMap
def quadratic (A : V →L[ℝ] V) (x : V) := ⟪x,A x⟫

theorem trace_eq : tr A = ∑ i, quadratic A (stdOrthonormalBasis ℝ V i) := by
  let b := stdOrthonormalBasis ℝ V
  rw [tr,LinearMap.trace_eq_matrix_trace ℝ b.toBasis,Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.repr_apply_apply]
  rfl

theorem rank_one_trace (x : V) : tr (rankOne ℝ x x) = ‖x‖^2 := by
  rw [trace_eq,← (stdOrthonormalBasis ℝ V).sum_sq_inner_right x]
  apply sum_congr rfl
  intro i _
  rw [quadratic,rankOne_apply,real_inner_smul_right,real_inner_comm x,sq]

end
end PolarHeat.Round.Harmonics
