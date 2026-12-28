/-
Adjoining a pair to an orthonormal list and assembling the associated
orthonormal columns.
-/
import ClassicalGroups.Pairs

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {T : Anti E} {U : Motion E}

theorem ortho_sum {ι κ : Type*} {v : ι → E} {w : κ → E}
    (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) (h : ∀ i j, ⟪v i,w j⟫_ℂ = 0) :
    Orthonormal ℂ (Sum.elim v w) := by
  classical
  apply orthonormal_iff_ite.mpr
  rintro (i|i) (j|j)
  · simp only [Sum.elim_inl, Sum.inl.injEq,orthonormal_iff_ite.mp hv]
  · simp [h]
  · simp [fun i j => inner_eq_zero_symm.mp (h i j)]
  · simp only [Sum.elim_inr,Sum.inr.injEq,orthonormal_iff_ite.mp hw]

namespace Pairs

variable (A : Pairs T U)

theorem free_anti {x : E} (h : A.Free x) : A.Free (T x) := by
  intro i
  constructor
  · apply (mul_eq_zero.mp _).resolve_left T.sign_ne
    rw [T.swap]
    exact inner_eq_zero_symm.mp (h i).2
  · rw [T.form,(h i).1,map_zero]

def extend {x : E} {z : ℂ} (h : A.Free x) (hn : ‖x‖ = 1)
    (ho : ⟪x,T x⟫_ℂ = 0) (he : U x = z • x) : Pairs T U where
  r := A.r + 1
  v := Fin.cons x A.v
  z := Fin.cons z A.z
  orth := by
    apply orthonormal_iff_ite.mpr
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (inner_of_unit hn).trans (if_pos rfl).symm
    · simp [fun i => (h i).1]
      exact (Fin.succ_ne_zero _).symm
    · simp [fun i => inner_eq_zero_symm.mp (h i).1]
    · simp [orthonormal_iff_ite.mp A.orth]
  split := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact ho
    · exact (h _).2
    · exact inner_eq_zero_symm.mp (A.free_anti h _).1
    · exact A.split _ _
  action := by
    intro i
    cases i using Fin.cases
    · exact he
    · exact A.action _

theorem extend_free {x y : E} {z : ℂ} (h : A.Free x) (hn : ‖x‖ = 1)
    (ho : ⟪x,T x⟫_ℂ = 0) (he : U x = z • x) (hy : A.Free y)
    (ht : T y = y) (hxy : ⟪x,y⟫_ℂ = 0) : (A.extend h hn ho he).Free y := by
  intro i
  cases i using Fin.cases
  · exact ⟨inner_eq_zero_symm.mp hxy,show ⟪y,T x⟫_ℂ = 0 by
      rw [← ht,T.form,inner_eq_zero_symm.mp hxy,map_zero]⟩
  · exact hy _

def columns : Fin A.r ⊕ Fin A.r → E := Sum.elim A.v (T.act ∘ A.v)

theorem columns_orth : Orthonormal ℂ A.columns := by
  refine ortho_sum A.orth ?_ A.split
  apply orthonormal_iff_ite.mpr
  intro i j
  simp only [Function.comp_apply,T.form,orthonormal_iff_ite.mp A.orth]
  split <;> simp

theorem columns_free {x : E} (h : A.Free x) (i) : ⟪x,A.columns i⟫_ℂ = 0 := by
  cases i with
  | inl i => exact (h i).1
  | inr i => exact (h i).2

def roots : Fin A.r ⊕ Fin A.r → ℂ := Sum.elim A.z (conj ∘ A.z)

theorem columns_eigen (h : Respects T U) (i) : U (A.columns i) = A.roots i • A.columns i := by
  cases i with
  | inl i => exact A.action i
  | inr i => exact eig_mate h (A.action i)

end Pairs
end Polar
end
end HeatKernel.ClassicalGroups
