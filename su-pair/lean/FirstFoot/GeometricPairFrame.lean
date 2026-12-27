/-
Reconstruction of the off-diagonal entries by the two rotations
for each unordered pair, with the factor one half.
-/
import FirstFoot.GeometricTangent

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Matrix

def piece (X : Mat n) (i j : Fin n) : Mat n :=
  (1/2:ℝ) • (pairing (rotation i j 1) X • rotation i j 1 +
    pairing (rotation i j I) X • rotation i j I)

variable {X : Mat n}

theorem Tangent.piece_eq (h : Tangent X) (i j : Fin n) :
    piece X i j = off i j (X i j) (X j i) := by
  obtain ⟨hr,hi⟩ := h.coordinate i j
  rw [piece,hr,hi,smul_add,smul_smul,smul_smul,show 1/2*(2*(X i j).re) = (X i j).re by ring,
    show 1/2*(2*(X i j).im) = (X i j).im by ring,h.entry i j]
  simp only [rotation,off,smul_add,smul_single,Complex.real_smul,Complex.conj_I,map_one,
    neg_neg,mul_one,mul_neg]
  rw [add_add_add_comm,← Matrix.single_add,← Matrix.single_add,Complex.re_add_im]
  have ha : -((X i j).re:ℂ) + ((X i j).im:ℂ)*I = -conj (X i j) := by
    apply Complex.ext <;> simp
  rw [ha]

theorem upper (X : Mat n) (i j : Fin n) :
    (∑ k, ∑ l ∈ Ioi k, Matrix.single k l (X k l)) i j = if i < j then X i j else 0 := by
  simp only [Matrix.sum_apply,Matrix.single_apply,ite_and,sum_ite_irrel,sum_ite_eq',
    sum_const_zero,mem_Ioi,mem_univ,if_true]

theorem lower (X : Mat n) (i j : Fin n) :
    (∑ k, ∑ l ∈ Ioi k, Matrix.single l k (X l k)) i j = if j < i then X i j else 0 := by
  simp only [Matrix.sum_apply,Matrix.single_apply,show ∀ k l, (l = i ∧ k = j) ↔ (k = j ∧ l = i)
    from fun _ _ => and_comm,ite_and,sum_ite_irrel,sum_ite_eq',sum_const_zero,mem_Ioi,mem_univ,if_true]

theorem Tangent.reconstruct (h : Tangent X) :
    Matrix.diagonal (fun i => X i i) + (∑ i, ∑ j ∈ Ioi i, piece X i j) = X := by
  simp only [h.piece_eq,off,sum_add_distrib]
  ext i j : 1
  rw [Matrix.add_apply,Matrix.add_apply,upper,lower,Matrix.diagonal_apply]
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · subst j; simp
  · simp [h,h.ne',not_lt.mpr h.le]

end
end HeatKernel.FirstFoot.Geometric
