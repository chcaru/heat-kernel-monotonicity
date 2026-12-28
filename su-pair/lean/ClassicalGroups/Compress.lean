/-
Compression and zero extension for arbitrary subsets of the coordinate axes.
-/
import ClassicalGroups.Splitting

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


def label (S : Finset (Fin n)) : S ≃ Fin S.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe S)

def slot (S : Finset (Fin n)) (a : Fin S.card) := ((label S).symm a).val

theorem slot_mem (S : Finset (Fin n)) (a : Fin S.card) : slot S a ∈ S :=
  ((label S).symm a).property

theorem slot_label (h : i ∈ S) : slot S (label S ⟨i,h⟩) = i := by simp [slot]

theorem label_slot (S : Finset (Fin n)) (a : Fin S.card) :
    label S ⟨slot S a,slot_mem S a⟩ = a := (label S).apply_symm_apply _

theorem slot_sum {M : Type} [AddCommMonoid M] {f : Fin n → M} (h : ∀ i, i ∉ S → f i = 0) :
    ∑ i, f i = ∑ a, f (slot S a) := by
  rw [← sum_subset (subset_univ S) (fun i _ hi => h i hi),sum_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl)]
  exact ((label S).symm.sum_comp (fun i : S => f i)).symm

def corner (S : Finset (Fin n)) (X : Mat n) := X.submatrix (slot S) (slot S)

def lay (S : Finset (Fin n)) : Mat S.card →ₗ[ℝ] Mat n where
  toFun A := Matrix.of fun i j => if hi : i ∈ S then
    if hj : j ∈ S then A (label S ⟨i,hi⟩) (label S ⟨j,hj⟩) else 0 else 0
  map_add' A B := by
    ext i j
    simp only [Matrix.of_apply,Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c A := by
    ext i j
    simp only [Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply]
    split_ifs <;> simp

theorem lay_in (A : Mat S.card) (hi : i ∈ S) (hj : j ∈ S) :
    lay S A i j = A (label S ⟨i,hi⟩) (label S ⟨j,hj⟩) := by simp [lay,hi,hj]

theorem lay_out (A : Mat S.card) (h : i ∉ S ∨ j ∉ S) : lay S A i j = 0 := by
  rcases h with h|h <;> simp [lay,h]

theorem lay_slot (A : Mat S.card) (a b : Fin S.card) :
    lay S A (slot S a) (slot S b) = A a b := by
  rw [lay_in A (slot_mem _ _) (slot_mem _ _),label_slot,label_slot]

theorem lay_injective (S : Finset (Fin n)) : Function.Injective (lay S) := by
  apply Function.LeftInverse.injective (g := corner S)
  intro A
  ext i j
  exact lay_slot A i j

theorem lay_corner (S : Finset (Fin n)) (X : Mat n) : lay S (corner S X) = P S * X * P S := by
  ext i j
  rw [P,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · simp [lay_in _ hi hj,corner,slot_label,hi,hj]
    simp [hj,lay_out _ (Or.inr hj)]
  simp [hi,lay_out _ (Or.inl hi)]
end
end HeatKernel.FirstFoot.Branches
