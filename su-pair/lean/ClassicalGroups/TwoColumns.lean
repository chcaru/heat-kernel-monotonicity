/-
Evaluation of a determinant with two exceptional columns.
-/
import ClassicalGroups.ColdTail

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

theorem two_columns (M : Matrix (Fin n) (Fin n) ℂ)
    (a b : Fin n) (hab : a ≠ b)
    (hM : ∀ i j, j ≠ a → j ≠ b → M i j = (1:Matrix (Fin n) (Fin n) ℂ) i j) :
    M.det = M a a*M b b-M b a*M a b := by
  classical
  let f := fun σ : Equiv.Perm (Fin n) => ∏ j, M (σ j) j
  have hp (σ : Equiv.Perm (Fin n)) (he : ∀ i, i ≠ a → i ≠ b → σ i = i) :
      f σ = M (σ a) a * M (σ b) b := by
    unfold f
    rw [← prod_subset (subset_univ {a,b}) (fun i _ hi => ?_),prod_pair hab]
    simp only [mem_insert,mem_singleton,not_or] at hi
    rw [hM _ _ hi.1 hi.2,he _ hi.1 hi.2,Matrix.one_apply_eq]
  have hn : (1:Equiv.Perm (Fin n)) ≠ Equiv.swap a b := by
    intro e
    exact hab (by simpa using DFunLike.congr_fun e a)
  rw [Matrix.det_apply,← sum_subset (subset_univ {1,Equiv.swap a b}) (fun σ _ hs => ?_),
    sum_pair hn]
  · unfold f at hp
    rw [hp 1 (by simp), hp (Equiv.swap a b) (fun _ h k => Equiv.swap_apply_of_ne_of_ne h k),
      Equiv.Perm.sign_one,Equiv.Perm.sign_swap hab]
    simp [sub_eq_add_neg]
  suffices f σ = 0 by unfold f at this;rw [this,smul_zero]
  by_contra h
  have he (i : Fin n) (hia : i ≠ a) (hib : i ≠ b) : σ i = i := by
    by_contra hne
    exact h (prod_eq_zero (mem_univ i) (by rw [hM _ _ hia hib,Matrix.one_apply_ne hne]))
  have hf (i : Fin n) (hi : i = a ∨ i = b) : σ i = a ∨ σ i = b := by
    by_contra! hj
    have : σ i = i := σ.injective (he _ hj.1 hj.2)
    exact hj.2 (this.trans (hi.resolve_left (fun h => hj.1 (this.trans h))))
  apply hs
  rcases hf a (.inl rfl) with h₁|h₁
  · have h₂ := (hf b (.inr rfl)).resolve_left (fun e => hab (σ.injective (h₁.trans e.symm)))
    apply mem_insert.mpr
    left
    apply Equiv.ext
    intro i
    by_cases ha : i = a
    · simp [ha,h₁]
    by_cases hb : i = b
    · simp [hb,h₂]
    exact he _ ha hb
  have h₂ := (hf b (.inr rfl)).resolve_right (fun e => hab (σ.injective (h₁.trans e.symm)))
  apply mem_insert_of_mem
  apply mem_singleton.mpr
  ext i
  by_cases ha : i = a
  · simp [ha,h₁]
  by_cases hb : i = b
  · simp [hb,h₂]
  rw [he _ ha hb,Equiv.swap_apply_of_ne_of_ne ha hb]
end
end HeatKernel.FirstFoot.Cold
