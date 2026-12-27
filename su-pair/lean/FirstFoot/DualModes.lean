/-
The leading determinant is a sum of two exponentials with opposite frequencies.
-/
import FirstFoot.DualPhase

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n : ℕ}

def principal (a : Sites n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => character n (a.r j) (a.y j) 0 i.val

def lastRow (a : Sites n) (j : Fin n) := character n (a.r j) (a.y j) 0 n

variable [NeZero n]

def secondary (a : Sites n) := cardinal (0 : Fin n) n *
  ((principal a).updateRow 0 (lastRow a)).det

theorem lead_factor (a : Sites n) (v : ℝ) :
    lead a v = Matrix.diagonal (fun i : Fin n => shiftPhase n v i.val) *
      (principal a).updateRow 0
        (principal a 0 + (Complex.exp (-2*(n*π*I*v))*cardinal (0 : Fin n) n) • lastRow a) := by
  ext i j
  rw [Matrix.diagonal_mul,Matrix.updateRow_apply,lead,Matrix.of_apply]
  by_cases hi : i = 0
  · subst i
    simp only [if_true,Fin.val_zero,Nat.cast_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,lastRow,
      principal,Matrix.of_apply]
    rw [character_factor n _ _ v 0,character_factor n _ _ v n,shift_end]
    ring
  have hv : i.val ≠ 0 := fun he => hi (Fin.ext he)
  rw [if_neg hv,if_neg hi,add_zero,character_factor]
  rfl

theorem two_modes (a : Sites n) (v : ℝ) :
    (lead a v).det = turnPhase n v * (principal a).det + (turnPhase n v)⁻¹ * secondary a := by
  have he : (principal a).updateRow 0 (principal a 0) = principal a := by
    ext i j
    rw [Matrix.updateRow_apply]
    split_ifs with h <;> simp_all only
  have hh : turnPhase n v * Complex.exp (-2*(n*π*I*v)) = (turnPhase n v)⁻¹ := by
    rw [turnPhase,← Complex.exp_add,← Complex.exp_neg]
    congr 1
    ring
  rw [lead_factor,Matrix.det_mul,Matrix.det_diagonal,phase_product,
    Matrix.det_updateRow_add,Matrix.det_updateRow_smul,he,← hh,secondary]
  ring

end DualHeat

end
end HeatKernel.FirstFoot
