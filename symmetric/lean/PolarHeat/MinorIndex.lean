/-
Index the exterior basis by sets of row indices with their increasing enumerations.
-/
import PolarHeat.MinorSum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {n : Type} [LinearOrder n] [Fintype n] {k : ℕ}

abbrev Index (n : Type) [LinearOrder n] [Fintype n] (k : ℕ) :=
  ↥((univ : Finset n).powersetCard k)

theorem size (S : Index n k) : #S.val = k := (mem_powersetCard.mp S.property).2

def rows (S : Index n k) : Fin k ↪o n := S.val.orderEmbOfFin (size S)

theorem rows_image (S : Index n k) : univ.image (rows S) = S.val := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact S.val.orderEmbOfFin_mem _ j
  · simp [size S, card_image_of_injective _ (rows S).injective]

def indexOf (f : Fin k → n) (h : Function.Injective f) : Index n k :=
  ⟨univ.image f,mem_powersetCard.mpr ⟨subset_univ _,by simp [card_image_of_injective _ h]⟩⟩

theorem reorder (f : Fin k → n) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin k), f = rows (indexOf f hf) ∘ σ := by
  let S := indexOf f hf
  have ht : ∀ i, ∃ j, rows S j = f i := fun i => by
    have h : f i ∈ univ.image (rows S) := by rw [rows_image]; exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨j,_,e⟩ := mem_image.mp h
    exact ⟨j,e⟩
  choose σ he using ht
  have hin : Function.Injective σ := fun i j h => hf (by rw [← he i, ← he j, h])
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hin), funext fun i => (he i).symm⟩

end
end PolarHeat.Grassmann
