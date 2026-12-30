/-
Separate injective terms by the size-k row set and its ordering.
-/
import PolarHeat.MinorIndex

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {n : Type} [LinearOrder n] [Fintype n] {k : ℕ}

theorem perm_index (S : Index n k) (σ : Equiv.Perm (Fin k)) :
    univ.image (rows S ∘ σ) = S.val := by
  rw [← image_image, show univ.image σ = univ from eq_univ_of_forall fun i =>
    mem_image.mpr ⟨σ.symm i,mem_univ _,σ.apply_symm_apply _⟩, rows_image]

theorem sum_injective (F : (Fin k → n) → ℝ)
    (hf : ∀ f, ¬Function.Injective f → F f = 0) :
    ∑ f, F f = ∑ S : Index n k, ∑ σ : Equiv.Perm (Fin k), F (rows S ∘ σ) := by
  classical
  rw [← sum_filter_of_ne (p := Function.Injective)
    (fun f _ h => by_contra fun e => h (hf f e)), ← Fintype.sum_prod_type']
  symm
  refine sum_bij (fun a _ => rows a.1 ∘ a.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun a _ => mem_filter.mpr ⟨mem_univ _, (rows a.1).injective.comp a.2.injective⟩
  · rintro ⟨S,σ⟩ _ ⟨T,τ⟩ _ h
    change rows S ∘ σ = rows T ∘ τ at h
    have st : S = T := Subtype.ext (by rw [← perm_index S σ, h, perm_index])
    subst T
    exact Prod.ext rfl (Equiv.ext fun i => (rows S).injective (congrFun h i))
  · intro f hf'
    obtain ⟨σ,hσ⟩ := reorder f (mem_filter.mp hf').2
    exact ⟨⟨_,σ⟩,mem_univ _,hσ.symm⟩

end
end PolarHeat.Grassmann
