/-
The commuting regular Clifford actions on the complexification of the real blade basis.
-/
import SpinCover.SpinBits

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

abbrev Plane (n : ℕ) := Polar.V (Fin n)
abbrev AlgebraSpace (n : ℕ) := Polar.V (Word n)

def realStructure (n : ℕ) : Anti (AlgebraSpace n) where
  act x := WithLp.toLp 2 (fun i => conj (x i))
  sign := 1
  parity := Or.inl rfl
  add x y := by ext i; simp
  smul a x := by ext i; simp
  form x y := by simp [PiLp.inner_apply,RCLike.inner_apply]
  square x := by ext i; simp

def jump (i : Fin n) (p : Finset (Fin n)) : Op (AlgebraSpace n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun s => sign p s * x (flip i s))
      map_add' := by intro x y;ext s;simp [mul_add]
      map_smul' := by intro a x;ext s;simp [mul_left_comm] }

theorem jump_apply (i : Fin n) (p : Finset (Fin n)) (x : AlgebraSpace n) (s : Word n) :
    jump i p x s = sign p s * x (flip i s) := rfl

def L (i : Fin n) := jump i (Iio i)
def R (i : Fin n) := jump i (Ioi i)

theorem L_real (i : Fin n) (x : AlgebraSpace n) :
    L i (realStructure n x) = realStructure n (L i x) := by
  ext s
  simp [realStructure,L,jump_apply,sign_real]

theorem L_square (i : Fin n) : L i * L i = 1 := by
  ext x s
  change L i (L i x) s = x s
  simp [L,jump_apply,sign_flip,← mul_assoc,sign_sq]

theorem L_self (i : Fin n) : star (L i) = L i := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    PiLp.inner_apply,PiLp.inner_apply]
  let e : Equiv.Perm (Word n) := ⟨flip i,flip i,flip_self i,flip_self i⟩
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro s _
  change ⟪x (flip i s),L i y (flip i s)⟫_ℂ = _
  simp [L,jump_apply,RCLike.inner_apply,sign_flip,sign_real,mul_left_comm,mul_assoc]

theorem anticommuting (h : i ≠ j) : L i * L j = -(L j * L i) := by
  ext x s
  change L i (L j x) s = -L j (L i x) s
  simp only [L,jump_apply,sign_flip,mem_Iio,flip_comm j i]
  rcases lt_or_gt_of_ne h with hl|hl <;> simp [hl,not_lt.mpr hl.le] <;> ring

theorem commuting (i j : Fin n) : L i * R j = R j * L i := by
  ext x s
  change L i (R j x) s = R j (L i x) s
  simp only [L,R,jump_apply,sign_flip,mem_Iio,mem_Ioi,flip_comm j i]
  split <;> ring
end
end HeatKernel.Spin
