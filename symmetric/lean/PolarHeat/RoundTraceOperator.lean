/-
Centered degree-two zonal functions are restrictions of symmetric trace-free rank-one corrections.
-/
import PolarHeat.RoundLaplacian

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

def corrected (x : V) : V →L[ℝ] V :=
  dimR V • (rankOne ℝ x x) - ‖x‖^2 • ContinuousLinearMap.id ℝ V

omit [FiniteDimensional ℝ V] in
theorem symmetric (x u v : V) : ⟪corrected x u,v⟫ = ⟪u,corrected x v⟫ := by
  simp only [corrected,_root_.sub_apply,_root_.smul_apply,
    ContinuousLinearMap.id_apply,rankOne_apply,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm u x]
  ring

theorem corrected_trace (x : V) : tr (corrected x) = 0 := by
  have he := rank_one_trace x
  unfold tr at *
  change LinearMap.trace ℝ V (dimR V • (rankOne ℝ x x).toLinearMap -
    ‖x‖^2 • LinearMap.id) = 0
  rw [map_sub,map_smul,map_smul,he,LinearMap.trace_id,smul_eq_mul,smul_eq_mul]
  exact sub_eq_zero.mpr (mul_comm _ _)

omit [FiniteDimensional ℝ V] in
theorem corrected_apply (x : V) (y : S V) :
    quadratic (corrected x) y.val = Qc x y := by
  rw [quadratic,Qc_apply,corrected,_root_.sub_apply,
    _root_.smul_apply,_root_.smul_apply,
    ContinuousLinearMap.id_apply,rankOne_apply,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,unit,real_inner_comm y.val x]
  ring

end
end PolarHeat.Round.Harmonics
