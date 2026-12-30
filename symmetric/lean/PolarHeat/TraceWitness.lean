/-
Every nonzero invariant subspace has a nonzero off-diagonal entry.
-/
import PolarHeat.TraceContrast

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {A B D : G} {i j a b : Nine} {M : Submodule ℝ G}

theorem Closed.supply (h : Closed M) (hn : M ≠ ⊥) :
    ∃ A ∈ M, ∃ i j, i ≠ j ∧ A i j ≠ 0 := by
  by_contra! hz
  obtain ⟨A,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨hs,ht⟩ := traceless.mp (h.1 ha)
  have hd : ∀ j, A j j = A 0 0 := by
    intro j
    by_cases e : j = 0
    · subst j; rfl
    have he := hz _ (h.orthogonal (mixes e) ha) j 0 e
    rw [mixed hs e] at he
    linarith
  have h₀ : A 0 0 = 0 := by
    simp only [trace,diag_apply,hd,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    norm_num at ht; exact ht
  apply ne
  ext i j
  by_cases e : i = j
  · subst j; exact (hd i).trans h₀
  exact hz A ha i j e

theorem Closed.full_basis (h : Closed M) (hn : M ≠ ⊥) :
    (∀ i j, i ≠ j → off i j ∈ M) ∧ (∀ i j, Grassmann.contrast i j ∈ M) := by
  obtain ⟨A,ha,i,j,e,f⟩ := h.supply hn
  have u : ∀ i j, i ≠ j → off i j ∈ M := fun _ _ g => h.all_off ha e f g
  exact ⟨u,h.contrast u⟩

end
end PolarHeat.Grassmann
