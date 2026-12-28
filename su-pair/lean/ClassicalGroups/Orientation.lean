/-
Real orientation correction at an involution by exchanging a paired basis vector with its mate.
-/
import ClassicalGroups.Involutions

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {r e : ℕ} {T : Anti E}

theorem swap_det {ι : Type} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ E)
    {i j : ι} (hne : i ≠ j) : determinant (b.equiv b (Equiv.swap i j)) = -1 := by
  let U := b.equiv b (Equiv.swap i j)
  have hm : LinearMap.toMatrix b.toBasis b.toBasis U.toLinearEquiv.toLinearMap =
      (1 : Matrix ι ι ℂ).submatrix (Equiv.swap i j) id := by
    ext k l
    rw [LinearMap.toMatrix_apply, Matrix.submatrix_apply,Matrix.one_apply]
    change (b.toBasis.repr (U (b l))) k = _
    rw [show U (b l) = b (Equiv.swap i j l) from OrthonormalBasis.equiv_apply_basis ..,
      show b.toBasis.repr (b _) = _ from b.toBasis.repr_self (Equiv.swap i j l)]
    simp only [Equiv.swap_apply_eq_iff,Finsupp.single_apply,id_eq]
    split_ifs <;> grind
  rw [determinant, ← LinearMap.det_toMatrix b.toBasis,hm,Matrix.det_permute,
    Equiv.Perm.sign_swap hne]
  simp

theorem exchange (h : T.sign = 1) (b : Frame T r e) (i : Fin r)
    {θ : Coord r} (hp : b.rotate θ * b.rotate θ = 1) :
    ∃ V : Motion E, Respects T V ∧ determinant V = -1 ∧
      V * (b.rotate θ).val = (b.rotate θ).val * V := by
  let a : Axis r e := .inl (.inl i)
  let c : Axis r e := .inl (.inr i)
  let V := b.b.equiv b.b (Equiv.swap a c)
  have he (j : Axis r e) : V (b.b j) = b.b (Equiv.swap a c j) :=
    OrthonormalBasis.equiv_apply_basis ..
  have hb (j : Fin r) : T (b.b (.inl (.inr j))) = b.b (.inl (.inl j)) := by
    rw [← b.mate,T.square,h,one_smul]
  refine ⟨V,?_,swap_det b.b (by simp [a,c]),?_⟩
  · apply respects_basis b.b
    rintro ((j|j)|j)
    · by_cases e : j = i <;> simp [he,a,c,e,Equiv.swap_apply_def,b.mate,hb]
    · by_cases e : j = i <;> simp [he,a,c,e,Equiv.swap_apply_def,b.mate,hb]
    · simp [he,a,c,Equiv.swap_apply_def,b.axis]
  apply motion_eq b.b
  intro j
  rw [motion_mul,motion_mul,Frame.rotate_apply,map_smul,he,Frame.rotate_apply]
  have hi := cis_real.mpr ((rotate_square b θ).mp hp i)
  rcases j with (j|j)|j
  · by_cases e : j = i <;> simp [a,c,e,Equiv.swap_apply_def,doubled,hi]
  · by_cases e : j = i <;> simp [a,c,e,Equiv.swap_apply_def,doubled,hi]
  · simp [a,c,Equiv.swap_apply_def,doubled]
end Polar
end
end HeatKernel.ClassicalGroups
