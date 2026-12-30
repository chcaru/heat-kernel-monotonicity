/-
The orthogonal projector onto the plane and its trace-free component.
-/
import PolarHeat.GrassmannFrame

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

attribute [local instance] frobenius

variable {A B : Frame}

def project (A : Frame) := A * Aᵀ

theorem transpose_project (A : Frame) : (project A)ᵀ = project A := by
  rw [project, transpose_mul,transpose_transpose]

theorem Stiefel.trace {A : Frame} (h : Stiefel A) : (project A).trace = 3 := by
  rw [project, trace_mul_comm, h, trace_one]; norm_num [Three]

theorem Stiefel.fix (h : Stiefel A) : project A * A = A := by
  rw [project,Matrix.mul_assoc,h,Matrix.mul_one]

theorem Stiefel.idempotent (h : Stiefel A) : project A * project A = project A := by
  change project A * (A * Aᵀ) = _
  rw [← Matrix.mul_assoc,h.fix]; rfl

def centered (A : Frame) := project A - (1/3 : ℝ) • (1 : G)

def component (h : Stiefel A) : ↥zeroTrace :=
  ⟨centered A,by
    rw [traceless]
    constructor
    · unfold Matrix.IsSymm centered
      rw [transpose_sub, transpose_project,transpose_smul,transpose_one]
    · unfold centered
      rw [trace_sub,h.trace,trace_smul,trace_one,Fintype.card_fin]
      norm_num⟩

theorem Stiefel.equivariant (h : Stiefel A) (g : SO) :
    turn g.val (component h).val = (component (h.transform g)).val := by
  change turn g.val (centered A) = centered (g.val * A)
  simp only [turn,centered,project,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,transpose_mul,Matrix.mul_assoc,
    (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp g.property).1]

end
end PolarHeat.Grassmann
