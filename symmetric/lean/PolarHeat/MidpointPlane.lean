/-
The Jacobi multiplier is sinc of half the adjoint frequency. This also covers the zero-frequency and singular directions.
-/
import PolarHeat.MidpointCommutator
import PolarHeat.JacobiLog

open Filter NormedSpace
open scoped Topology ContDiff

namespace PolarHeat.MatrixFlow
noncomputable section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable {A B C : R} {r : ℝ}

lemma middle_plane (hb : ⁅A,B⁆ = r • C) (hc : ⁅A,C⁆ = -(r • B)) :
    middle A B = Real.sinc (r/2) • B := by
  by_cases h : r = 0
  · subst r
    rw [zero_smul,Ring.lie_def,sub_eq_zero,← commute_iff_eq] at hb
    simp [middle_comm hb]
  apply smul_right_injective R h
  dsimp only
  rw [middle_plane_aux hb hc,smul_smul,Real.sinc_of_ne_zero (div_ne_zero h (two_ne_zero))]
  congr 1
  field_simp

lemma middle_square (h : ⁅A,⁅A,B⁆⁆ = -(r^2 • B)) :
    middle A B = Real.sinc (r/2) • B ∨ r = 0 := by
  by_cases hr : r = 0
  · exact Or.inr hr
  left
  apply middle_plane (C := r⁻¹ • ⁅A,B⁆)
  · rw [smul_inv_smul₀ hr]
  rw [Bracket.smul_right,h,smul_neg,smul_smul,sq,inv_mul_cancel_left₀ hr]

end
end PolarHeat.MatrixFlow
