/-
The normalized projection coefficient is one half of the overlap trace minus one half.
-/
import PolarHeat.GrassmannProjection

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

attribute [local instance] frobenius

variable {A B : Frame}

theorem inner_component (h : Stiefel A) (k : Stiefel B) :
    ⟪component h, component k⟫ = (project A * project B).trace - 1 := by
  change (centered A * (centered B)ᵀ).trace = _
  rw [centered, centered, transpose_sub, transpose_project, transpose_smul, transpose_one,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one,trace_sub,trace_sub,trace_smul,trace_smul,trace_sub,h.trace,k.trace,
    trace_smul,trace_one,Fintype.card_fin]
  norm_num

theorem Stiefel.component_sq (h : Stiefel A) : ‖component h‖^2 = 2 := by
  rw [← real_inner_self_eq_norm_sq,inner_component,h.idempotent,h.trace]
  norm_num

theorem recombine (A B : Frame) :
    (project A * project B).trace = ((Aᵀ * B)*(Aᵀ * B)ᵀ).trace := by
  unfold project
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

end
end PolarHeat.Grassmann
