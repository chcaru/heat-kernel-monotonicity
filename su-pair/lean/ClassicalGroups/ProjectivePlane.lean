/-
The middle conjugacy class and the projective plane are exchanged by ambient affine diffeomorphisms.
-/
import ClassicalGroups.ProjectorModel

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

def toPlane (X : Mat 3) := (1/2:ℝ) • (X+1)
def reflectLine (X : Mat 3) := (2:ℝ) • X - 1

theorem reflect_project (X : Mat 3) : reflectLine (toPlane X) = X := by
  unfold reflectLine toPlane; module

theorem project_reflect (X : Mat 3) : toPlane (reflectLine X) = X := by
  unfold reflectLine toPlane; module

theorem reflect_base : reflectLine (e 1) = P0.val := by
  rw [reflectLine,middle,e,← Matrix.diagonal_smul,← Matrix.diagonal_one,
    Matrix.diagonal_sub,Matrix.diagonal_eq_diagonal_iff]
  intro i
  fin_cases i <;> norm_num [Complex.real_smul]

theorem ad_one (U : unitary (Mat 3)) : ad U 1 = 1 := by
  rw [ad_eq,mul_one,U.property.2]

theorem ad_in (U : unitary (Mat 3)) (P : SU 3) :
    ad U P.val ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  obtain ⟨h,h'⟩ := Matrix.mem_specialUnitaryGroup_iff.mp P.property
  constructor
  · exact (unitary (Mat 3)).mul_mem ((unitary (Mat 3)).mul_mem U.property h) (star U).property
  rw [ad_eq,Matrix.det_mul,Matrix.det_mul,h',mul_one,← Matrix.det_mul,U.property.2,Matrix.det_one]

theorem projective_plane :
    ContDiff ℝ ∞ toPlane ∧ ContDiff ℝ ∞ reflectLine ∧
    Function.LeftInverse reflectLine toPlane ∧ Function.RightInverse reflectLine toPlane ∧
    ∀ X : Mat 3, (∃ P : SU 3, P.val=X ∧ orbit P P0) ↔ Projective (toPlane X) := by
  refine ⟨by unfold toPlane; fun_prop,by unfold reflectLine; fun_prop,reflect_project,
    project_reflect,fun X => ?_⟩
  rw [projective_iff]
  constructor
  · rintro ⟨P,rfl,U,hU⟩
    have he : P.val = ad U P0.val := by rw [ad_eq,← hU,mul_assoc,U.property.2,mul_one]
    exact ⟨U,by rw [he,← reflect_base,reflectLine,map_sub,map_smul,ad_one]; exact project_reflect _⟩
  rintro ⟨U,hU⟩
  have he : X = ad U P0.val := by
    rw [← reflect_base,reflectLine,map_sub,map_smul,ad_one,← hU]
    exact (reflect_project _).symm
  exact ⟨⟨_,ad_in U P0⟩,he.symm,U,from_ad _ _⟩
end
end HeatKernel.FirstFoot.Triangle
