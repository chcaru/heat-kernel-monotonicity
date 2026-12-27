/-
Finite Cauchy–Binet in a form that extends to infinite series without
choosing an enumeration of increasing tuples.
-/
import ClassicalGroups.Elimination

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

variable {r : ℕ} {R : Type*} [CommRing R]

def tuples (r : ℕ) (S : Finset ℕ) := Fintype.piFinset fun _ : Fin r => S

@[simp] theorem mem_tuples {K : Fin r → ℕ} {S : Finset ℕ} :
    K ∈ tuples r S ↔ ∀ i, K i ∈ S := Fintype.mem_piFinset

theorem mixed_sum (W A : ℕ → Fin r → R) (S : Finset ℕ) (σ : Equiv.Perm (Fin r)) :
    (∑ K ∈ tuples r S, (Equiv.Perm.sign σ • (∏ i, W (K (σ i)) i)) *
       (Matrix.of (A ∘ K)).det) = (Matrix.of fun i j => ∑ k ∈ S, W k i * A k j).det := by
  rw [det_sum_expansion (fun i k => W k i) A (fun _ => S)]
  refine sum_bij' (fun K _ => K ∘ σ) (fun K _ => K ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
  · exact fun K h => mem_tuples.mpr fun i => mem_tuples.mp h _
  · exact fun K h => mem_tuples.mpr fun i => mem_tuples.mp h _
  · intro K _
    funext i
    simp
  · intro K _
    funext i
    simp
  · intro K _
    change _ = (∏ i, W (K (σ i)) i) * ((Matrix.of (A ∘ K)).submatrix σ id).det
    rw [Matrix.det_permute,Units.smul_def,zsmul_eq_mul]
    ring

theorem binet (W A : ℕ → Fin r → R) (S : Finset ℕ) :
    (∑ K ∈ tuples r S, (Matrix.of (W ∘ K)).det * (Matrix.of (A ∘ K)).det) =
    (r.factorial : R) * (Matrix.of fun i j => ∑ k ∈ S, W k i * A k j).det := by
  simp_rw [show ∀ K, (Matrix.of (W ∘ K)).det =
      ∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, W (K (σ i)) i from
        fun K => Matrix.det_apply _, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mixed_sum W A S]
  rw [sum_const, card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem mixed_perm (W A : ℕ → Fin r → R) (K : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    (Matrix.of (W ∘ (K ∘ σ))).det * (Matrix.of (A ∘ (K ∘ σ))).det =
    (Matrix.of (W ∘ K)).det * (Matrix.of (A ∘ K)).det := by
  change ((Matrix.of (W ∘ K)).submatrix σ id).det *
    ((Matrix.of (A ∘ K)).submatrix σ id).det = _
  rw [Matrix.det_permute, Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]


theorem det_repeated (W : ℕ → Fin r → R) {K : Fin r → ℕ} (h : ¬Function.Injective K) :
    (Matrix.of (W ∘ K)).det = 0 := by
  rw [Function.Injective] at h
  push Not at h
  obtain ⟨i,j,eq,ne⟩ := h
  exact Matrix.det_zero_of_row_eq ne (congrArg W eq)

theorem sort_strict {K : Fin r → ℕ} (h : Function.Injective K) :
    StrictMono (K ∘ Tuple.sort K) :=
  (Tuple.monotone_sort K).strictMono_of_injective (h.comp (Tuple.sort K).injective)
end
end HeatKernel.ClassicalGroups
