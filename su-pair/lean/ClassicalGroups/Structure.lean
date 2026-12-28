/-
Real and quaternionic structures on a Hermitian space. The sign of
the square distinguishes the two cases.
-/
import Mathlib

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An antiunitary with square either +1 or -1. -/
structure Anti (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  act : E → E
  sign : ℂ
  parity : sign = 1 ∨ sign = -1
  add : ∀ x y, act (x+y) = act x + act y
  smul : ∀ (a : ℂ) x, act (a • x) = conj a • act x
  form : ∀ x y, ⟪act x, act y⟫_ℂ = conj ⟪x,y⟫_ℂ
  square : ∀ x, act (act x) = sign • x

abbrev Motion (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E ≃ₗᵢ[ℂ] E

instance : CoeFun (Anti E) (fun _ => E → E) := ⟨Anti.act⟩

def Respects (T : Anti E) (U : Motion E) := ∀ x, U (T x) = T (U x)

namespace Anti

variable (T : Anti E)

theorem sign_ne : T.sign ≠ 0 := T.parity.elim (fun h => h ▸ one_ne_zero) (fun h => by rw [h]; simp)

@[simp] theorem zero : T 0 = 0 := by
  simpa using T.smul 0 0

theorem real_smul (c : ℝ) (x : E) : T (c • x) = c • T x := by
  simpa using T.smul (c:ℂ) x

theorem norm_eq (x : E) : ‖T x‖ = ‖x‖ := by
  have he := congrArg (RCLike.re (K := ℂ)) (T.form x x)
  simp only [RCLike.conj_re,inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg x,norm_nonneg (T x)]

theorem swap (x y : E) : T.sign * ⟪T x,y⟫_ℂ = ⟪T y,x⟫_ℂ := by
  rw [← inner_smul_right, ← T.square, T.form,inner_conj_symm]

theorem fixed_sign {x : E} (he : T x = x) (hn : x ≠ 0) : T.sign = 1 := by
  have h := T.square x
  rw [he,he] at h
  exact smul_left_injective ℂ hn (h.symm.trans (one_smul ℂ x).symm)

theorem nonorth {x : E} (hx : ⟪x,T x⟫_ℂ ≠ 0) : T.sign = 1 := by
  have he := T.swap x x
  exact mul_right_cancel₀ (mt inner_eq_zero_symm.mp hx) (he.trans (one_mul _).symm)

end Anti

theorem eig_unit {U : Motion E} {x : E} {z : ℂ} (hx : x ≠ 0) (he : U x = z • x) : ‖z‖ = 1 := by
  have h := U.norm_map x
  rw [he,norm_smul] at h
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (h.trans (one_mul _).symm)

theorem eig_mate {T : Anti E} {U : Motion E} (h : Respects T U)
    {x : E} {z : ℂ} (he : U x = z • x) : U (T x) = conj z • T x := by
  rw [h,he,T.smul]

theorem eig_real {T : Anti E} {U : Motion E} (h : Respects T U)
    {x : E} {z : ℂ} (he : U x = z • x) (hx : ⟪x,T x⟫_ℂ ≠ 0) : z = 1 ∨ z = -1 := by
  have hh := U.inner_map_map x (T x)
  rw [he,eig_mate h he,inner_smul_left,inner_smul_right,← mul_assoc] at hh
  have h' := congrArg (starRingEnd ℂ) (mul_right_cancel₀ hx (hh.trans (one_mul _).symm))
  simp only [map_mul,starRingEnd_self_apply,map_one] at h'
  exact eq_or_eq_neg_of_sq_eq_sq _ _ (by simpa [sq] using h')
end Polar
end
end HeatKernel.ClassicalGroups
