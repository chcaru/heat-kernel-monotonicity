/-
Orthogonal pairs of eigenvectors and the remaining possible real
eigenlines. Two real eigenlines with the same sign can be joined into
one conjugate pair by the change of basis x + i y, x - i y.
-/
import ClassicalGroups.Structure

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {T : Anti E} {U : Motion E}

theorem inner_of_unit {x : E} (h : ‖x‖ = 1) : ⟪x,x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,h,RCLike.ofReal_one,one_pow]

def unitize (x : E) := (‖x‖:ℂ)⁻¹ • x

theorem unitize_norm {x : E} (h : x ≠ 0) : ‖unitize x‖ = 1 := by
  rw [unitize,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem inner_unitize {x y : E} (h : ⟪x,y⟫_ℂ = 0) : ⟪unitize x,y⟫_ℂ = 0 := by
  rw [unitize,inner_smul_left,h,mul_zero]

theorem unitize_pair {x : E} (h : ⟪x,T x⟫_ℂ = 0) : ⟪unitize x,T (unitize x)⟫_ℂ = 0 := by
  rw [unitize,T.smul,inner_smul_right,inner_smul_left,h,mul_zero,mul_zero]

theorem unitize_fixed {x : E} (h : T x = x) : T (unitize x) = unitize x := by
  simp [unitize,T.smul,h]

theorem unitize_eigen {x : E} {z : ℂ} (h : U x = z • x) : U (unitize x) = z • unitize x := by
  rw [unitize,map_smul,h,smul_comm]

def combine (x y : E) := x + Complex.I • y

theorem combine_ne {x y : E} (hx : ‖x‖ = 1) (hy : ⟪x,y⟫_ℂ = 0) : combine x y ≠ 0 := by
  intro e
  have h := congrArg (fun v => ⟪x,v⟫_ℂ) e
  simp only [combine,inner_add_right,inner_smul_right,inner_of_unit hx,hy,inner_zero_right,mul_zero,add_zero] at h
  exact one_ne_zero h

theorem combine_mate {x y : E} (ex : T x = x) (ey : T y = y) (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (h : ⟪x,y⟫_ℂ = 0) :
    ⟪combine x y,T (combine x y)⟫_ℂ = 0 := by
  have h' := inner_eq_zero_symm.mp h
  rw [combine,T.add,T.smul,ex,ey]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,inner_of_unit hx,
    inner_of_unit hy,h,h',Complex.conj_I]
  linear_combination Complex.I_sq

theorem combine_eigen {x y : E} {z : ℂ} (hx : U x = z • x) (hy : U y = z • y) :
    U (combine x y) = z • combine x y := by
  rw [combine,map_add,map_smul,hx,hy,smul_add,smul_comm Complex.I]

structure Pairs (T : Anti E) (U : Motion E) where
  r : ℕ
  v : Fin r → E
  z : Fin r → ℂ
  orth : Orthonormal ℂ v
  split : ∀ i j, ⟪v i,T (v j)⟫_ℂ = 0
  action : ∀ i, U (v i) = z i • v i

namespace Pairs

variable (A : Pairs T U)

def Free (x : E) := ∀ i, ⟪x,A.v i⟫_ℂ = 0 ∧ ⟪x,T (A.v i)⟫_ℂ = 0

theorem free_zero : A.Free 0 := fun _ => by simp

theorem free_unit {x : E} (h : A.Free x) : A.Free (unitize x) :=
  fun i => ⟨inner_unitize (h i).1,inner_unitize (h i).2⟩

theorem free_combine {x y : E} (hx : A.Free x) (hy : A.Free y) : A.Free (combine x y) :=
  fun i => by simp [combine,(hx i).1,(hy i).1,(hx i).2,(hy i).2]

def nil (T : Anti E) (U : Motion E) : Pairs T U :=
  ⟨0,Fin.elim0,Fin.elim0,orthonormal_iff_ite.mpr (fun i => Fin.elim0 i),
    fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

end Pairs
end Polar
end
end HeatKernel.ClassicalGroups
