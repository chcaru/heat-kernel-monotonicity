/-
The three vertices, their matrix representatives, and the two central minima.
-/
import ClassicalGroups.StationaryThree

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

open Transitions (scalar lift lift_phase)

abbrev P0 := triple_reduction.group π 0

abbrev center (j : ℤ) := scalar (0:Fin 3) j

theorem half : Turns.phase (1/2) = -1 := by
  unfold Turns.phase
  convert! Complex.exp_pi_mul_I using 2
  push_cast
  ring

theorem pole : triple_reduction.group 0 0 = 1 := by
  apply Subtype.ext
  change point (triple 0 0) = 1
  rw [show triple 0 0 = 0 by ext i; fin_cases i <;> simp [triple],point_zero]

theorem middle : P0.val = Matrix.diagonal ![-1,1,-1] := by
  change Matrix.diagonal (Turns.phase ∘ triple π 0) = _
  apply congrArg Matrix.diagonal
  have hp : Turns.phase (-(1/2)) = -1 := by
    rw [← half]
    exact same_phase.mpr ⟨-1,by norm_num⟩
  funext i
  fin_cases i
  · change Turns.phase (triple π 0 0) = -1
    rw [triple0,add_zero,show π/(2*π) = 1/2 by field_simp,half]
  · change Turns.phase (triple π 0 1) = 1
    simp [triple1,Turns.phase]
  · change Turns.phase (triple π 0 2) = -1
    rw [triple2,zero_sub,show -π/(2*π) = -(1/2) by field_simp,hp]

theorem square : P0 * P0 = 1 := by
  apply Subtype.ext
  change P0.val * P0.val = 1
  rw [middle,Matrix.diagonal_mul_diagonal]
  have he : (fun i : Fin 3 => (![-1,1,-1] i : ℂ)* ![-1,1,-1] i) = fun _ => 1 := by
    funext i; fin_cases i <;> norm_num
  rw [he,Matrix.diagonal_one]

theorem far_point : triple_reduction.group π (π/3) = center (-1) := by
  apply Subtype.ext
  change point (triple π (π/3)) = point (lift (0:Fin 3) (-1))
  have he : triple π (π/3) = lift (0:Fin 3) (-1) := by
    funext i
    fin_cases i <;> norm_num [triple,lift,Lattice.move] <;> field_simp <;> ring
  rw [he]

theorem other_point : triple_reduction.group π (-(π/3)) = center 1 := by
  apply Subtype.ext
  change point (triple π (-(π/3))) = point (lift (0:Fin 3) 1)
  apply congrArg Matrix.diagonal
  funext i
  simp only [Function.comp_apply,lift_phase,Transitions.root]
  apply same_phase.mpr
  fin_cases i
  · exact ⟨0,by norm_num [triple]; field_simp; ring⟩
  · exact ⟨0,by norm_num [triple]; field_simp⟩
  · exact ⟨-1,by norm_num [triple]; field_simp; ring⟩
end
end HeatKernel.FirstFoot.Triangle
