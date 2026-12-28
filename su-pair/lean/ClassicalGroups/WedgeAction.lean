/-
The exterior-square representation is unitary and continuous.
-/
import ClassicalGroups.Blade

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

theorem unit_transpose (h : A ∈ unitaryGroup (Fin 4) ℂ) :
    Aᵀ * star Aᵀ = 1 := by
  have he : (star A)ᵀ = star Aᵀ := by ext i j; rfl
  rw [← he,← Matrix.transpose_mul,h.1,Matrix.transpose_one]

theorem wedge_unit (h : A ∈ unitaryGroup (Fin 4) ℂ) (x y : Space) :
    ⟪wedge A x,wedge A y⟫_ℂ = ⟪x,y⟫_ℂ := by
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [← plane_trace,← plane_trace,wedge_eq,wedge_eq,star_mul,star_mul,
    ← mul_assoc _ (A*extPlane y),Matrix.trace_mul_cycle,
    ← mul_assoc Aᵀ (star Aᵀ),unit_transpose h,one_mul,mul_assoc,← mul_assoc (star A),h.1,one_mul]

def induced (A : Mat 4) (h : A ∈ unitaryGroup (Fin 4) ℂ) : Polar.Motion Space :=
  let m := (wedgeL A).isometryOfInner (wedge_unit h)
  LinearIsometryEquiv.ofSurjective m (LinearMap.surjective_of_injective (f := wedgeL A) m.injective)

theorem induced_apply (A : Mat 4) (h : A ∈ unitaryGroup (Fin 4) ℂ) (x : Space) :
    induced A h x = wedge A x := rfl

def action (A : SU 4) := induced A.val A.property.1

theorem wedge_cont (x : Space) : Continuous (fun A : Mat 4 => wedge A x) := by
  have hu : Continuous (fun A : Mat 4 => unplan A) := by
    refine basis.repr.symm.continuous.comp (f := fun A => WithLp.toLp 2 (readSix A)) ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℂ)).comp (f := readSix) ?_
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_id (X := Mat 4)).matrix_elem 0 1
    · exact (continuous_id (X := Mat 4)).matrix_elem 0 2
    · exact (continuous_id (X := Mat 4)).matrix_elem 0 3
    · exact (continuous_id (X := Mat 4)).matrix_elem 2 3
    · exact (continuous_id (X := Mat 4)).matrix_elem 3 1
    · exact (continuous_id (X := Mat 4)).matrix_elem 1 2
  have ht : Continuous (fun A : Mat 4 => Aᵀ) :=
    continuous_matrix fun i j => continuous_id.matrix_elem j i
  exact hu.comp ((continuous_id.mul continuous_const).mul ht)

theorem action_cont (x : Space) : Continuous (fun A : SU 4 => action A x) :=
  (wedge_cont x).comp continuous_subtype_val

theorem action_mul (A B : SU 4) (x : Space) :
    action (A*B) x = action A (action B x) := wedge_mul A.val B.val x

theorem action_one (x : Space) : action 1 x = x := wedge_one _

theorem action_plane (A : SU 4) (x : Space) :
    extPlane (action A x) = A.val * extPlane x * A.valᵀ := wedge_eq A.val x
end
end HeatKernel.FirstFoot.Cover
