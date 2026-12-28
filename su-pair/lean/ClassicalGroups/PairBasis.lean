/-
Complementary two-forms in an orthonormal basis exchanged by real conjugation.
-/
import ClassicalGroups.SimplySU
import ClassicalGroups.Decrease

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

abbrev six := Polar.SO (by decide : 2 ≤ 6)
abbrev Space := Polar.V (Fin 6)
abbrev T := six.T
abbrev Ortho := six.El

abbrev Index := Axis 3 0
def ordering : Index ≃ Fin 6 :=
  (Equiv.sumEmpty (Fin 3 ⊕ Fin 3) (Fin 0)).trans finSumFinEquiv

def basis : OrthonormalBasis (Fin 6) ℂ Space :=
  (six.frame 1 1).b.reindex ordering

def mate (i : Fin 6) : Fin 6 := ![3,4,5,0,1,2] i

theorem base_mate (i) : T (basis i) = basis (mate i) := by
  let b : Frame T 3 0 := six.frame 1 1
  have first (i : Fin 3) := b.mate i
  have second (i : Fin 3) : T (b.b (.inl (.inr i))) = b.b (.inl (.inl i)) := by
    rw [← b.mate,T.square,show T.sign = 1 from rfl,one_smul]
  simp only [basis,OrthonormalBasis.reindex_apply]
  fin_cases i
  · exact first 0
  · exact first 1
  · exact first 2
  · exact second 0
  · exact second 1
  · exact second 2

def c (x : Space) := WithLp.ofLp (basis.repr x)

theorem c_basis (i k) : c (basis i) k = if k = i then 1 else 0 := by
  rw [c,OrthonormalBasis.repr_apply_apply,orthonormal_iff_ite.mp basis.orthonormal]

theorem c_mate (x : Space) (i) : c (T x) i = conj (c x (mate i)) := by
  have hi : basis i = T (basis (mate i)) := by
    rw [base_mate,show mate (mate i) = i by fin_cases i <;> rfl]
  rw [c,c,OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,hi,T.form]

theorem c_inner (x y : Space) : ⟪x,y⟫_ℂ = ∑ i, conj (c x i) * c y i := by
  rw [← basis.sum_inner_mul_inner x y]
  simp only [c,OrthonormalBasis.repr_apply_apply,inner_conj_symm]

theorem c_add (x y : Space) (i) : c (x+y) i = c x i + c y i := by simp [c]

theorem c_smul (a : ℂ) (x : Space) (i) : c (a • x) i = a * c x i := by simp [c]

theorem sum_six {D : Type*} [AddCommMonoid D] (f : Fin 6 → D) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_four]
  simp only [add_assoc]
  rfl
end
end HeatKernel.FirstFoot.Cover
