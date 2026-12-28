/-
Determinant correction in a reserved column and the last-column argument for special unitary frames.
-/
import ClassicalGroups.PerturbColumn

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open scoped Matrix.Norms.L2Operator ComplexConjugate unitInterval
open Matrix

variable {n : ℕ} {x y : Fin n → ℂ}

variable {A : Mat n}

def patch (j : Fin n) (a : ℂ) : Mat n := Matrix.diagonal (fun k => if k = j then a else 1)
def repair (j : Fin n) (A : Mat n) := A * patch j (star A.det)

theorem patch_det (j : Fin n) (a : ℂ) : (patch j a).det = a := by
  simp [patch,det_diagonal]

theorem repair_su (j : Fin n) (h : A ∈ unitaryGroup (Fin n) ℂ) :
    repair j A ∈ specialUnitaryGroup (Fin n) ℂ := by
  have he : A.det * star A.det = 1 := by
    rw [← det_conjTranspose,← star_eq_conjTranspose,← det_mul,h.2,det_one]
  refine mem_specialUnitaryGroup_iff.mpr ⟨?_,?_⟩
  · apply (unitaryGroup (Fin n) ℂ).mul_mem h
    have hp : star (patch j (star A.det)) = patch j A.det := by
      ext i k
      by_cases hi : i = k
      · subst k; by_cases hh : i=j <;> simp [star_apply,patch,hh]
      · simp [star_apply,patch,hi,Ne.symm hi]
    rw [mem_unitaryGroup_iff',hp,patch,patch,
      diagonal_mul_diagonal]
    apply diagonal_eq_one.mpr
    ext i
    by_cases hi : i = j <;> simp [hi]
    exact he
  rw [repair,det_mul,patch_det,he]

theorem repair_eq (j : Fin n) (h : A ∈ specialUnitaryGroup (Fin n) ℂ) :
    repair j A = A := by simp [repair,patch,(mem_specialUnitaryGroup_iff.mp h).2]

theorem repair_col {i j : Fin n} (h : i ≠ j) (A : Mat n) : (repair j A).col i = A.col i := by
  funext k
  simp [repair,patch,col_apply,mul_diagonal,h]

theorem repair_cont {D : Type*} [TopologicalSpace D] {f : D → Mat n}
    (hf : Continuous f) (j : Fin n) : Continuous (fun z => repair j (f z)) := by
  refine hf.mul (g := fun z => patch j (star (f z).det)) ?_
  apply continuous_matrix
  intro i k
  simp only [patch,diagonal_apply]
  split_ifs <;> fun_prop

theorem col_dot (h : A ∈ unitaryGroup (Fin n) ℂ) (i k : Fin n) :
    star (A.col i) ⬝ᵥ (A.col k) = if i = k then 1 else 0 := by
  simpa [Matrix.mul_apply,Matrix.star_apply,dotProduct,one_apply] using
    congrArg (fun B : Mat n => B i k) h.1

theorem col_orth (h : A ∈ unitaryGroup (Fin n) ℂ) {i k : Fin n}
    (ha : A.col i = axis i) (hi : i ≠ k) : A.col k i = 0 := by
  have hh := col_dot h i k
  simpa [ha,axis,hi] using hh

theorem last_column (j : Fin n) (h : A ∈ specialUnitaryGroup (Fin n) ℂ)
    (he : ∀ i, i ≠ j → A.col i = axis i) : A = 1 := by
  have hu := (mem_specialUnitaryGroup_iff.mp h).1
  have ha : A = patch j (A j j) := by
    ext i k
    by_cases hk : k = j
    · subst k
      by_cases hi : i = j
      · simp [hi,patch]
      simpa [patch,diagonal_apply,hi] using col_orth hu (he i hi) hi
    by_cases hh : i = k
    · subst i; simpa [patch,axis,hk] using congrFun (he k hk) k
    simpa [patch,diagonal_apply,axis,hh] using congrFun (he k hk) i
  have hd := (mem_specialUnitaryGroup_iff.mp h).2
  rw [ha,patch_det] at hd
  rw [ha,hd]
  simp [patch]
end
end HeatKernel.FirstFoot.Cover
