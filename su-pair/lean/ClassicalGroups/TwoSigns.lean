/-
The kernel of the exterior-square map is exactly the two central signs.
-/
import ClassicalGroups.ExteriorMap

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

def minus : SU 4 := ⟨-1,mem_specialUnitaryGroup_iff.mpr
  ⟨mem_unitaryGroup_iff.mpr (by simp),by norm_num [Matrix.det_neg]⟩⟩

theorem minus_ne : minus ≠ 1 := by
  intro he
  have h := congrArg (fun A : SU 4 => A.val 0 0) he
  change (-1 : Mat 4) 0 0 = (1 : Mat 4) 0 0 at h
  norm_num at h

theorem pair_id {f : Fin 4 → ℂ} (hp : ∀ i, f (lo i) * f (hi i) = 1) :
    Matrix.diagonal f = (1 : Mat 4) ∨ Matrix.diagonal f = -(1 : Mat 4) := by
  have h1 : f 0 * f 1 = 1 := hp 0
  have h2 : f 0 * f 2 = 1 := hp 1
  have h3 : f 0 * f 3 = 1 := hp 2
  have h4 : f 1 * f 2 = 1 := hp 5
  have he := left_ne_zero_of_mul_eq_one h1
  have h01 := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h2) (h2.trans h4.symm)
  have h12 := mul_left_cancel₀ he (h1.trans h2.symm)
  have h13 := mul_left_cancel₀ he (h1.trans h3.symm)
  have hf : f = fun _ => f 0 := by
    funext i
    fin_cases i
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
    · exact (h01.trans h13).symm
  have hh : f 0 ^ 2 = (1 : ℂ)^2 := by rw [sq,one_pow,← h1];exact congrArg (f 0 * ·) h01
  rw [hf]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hh with h|h
  · left;rw [h,Matrix.diagonal_one]
  right
  rw [h,← Matrix.diagonal_neg,Matrix.diagonal_one]

theorem kernel_pair {P : SU 4} : project P = 1 ↔ P = 1 ∨ P = minus := by
  constructor
  · intro hP
    obtain ⟨B,h⟩ := MetricHeat.coordinates_exist (by decide : 0 < 4)
    obtain ⟨u,⟨_,U,hu⟩,_⟩ := CommonRay.intrinsic (by decide) h 1 P
    rw [inv_one,one_mul] at hu
    have hs (i) : (Turns.phase ∘ u) (lo i) * (Turns.phase ∘ u) (hi i) = 1 := by
      rw [Function.comp_apply,Function.comp_apply,← phase_pair]
      apply smul_left_injective ℂ ((rotated U).orthonormal.ne_zero i)
      change _ • rotated U i = (1:ℂ) • rotated U i
      rw [← spectral U hu,← project_apply,hP,one_smul]
      rfl
    have he : P.val = U.val * Turns.point u * star U.val := by
      rw [← hu,mul_assoc,U.property.2,mul_one]
    unfold Turns.point at he
    rcases pair_id hs with hh | hh
    · left;apply Subtype.ext;rw [he,hh,mul_one,U.property.2];rfl
    right;apply Subtype.ext;rw [he,hh,mul_neg,mul_one,neg_mul,U.property.2];rfl
  rintro (rfl|rfl)
  · exact map_one project
  exact negative minus rfl
end
end HeatKernel.FirstFoot.Cover
