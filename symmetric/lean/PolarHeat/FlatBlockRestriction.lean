/-
The three Gram descriptions are unchanged in a containing subspace.
-/
import PolarHeat.FlatBlockCell

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open Deck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {L : Submodule ℤ V} {S : ι → Submodule ℤ V}

theorem restrict {W : Submodule ℝ V} {A : Submodule ℤ W}
    (e : L = A.map (W.subtype.restrictScalars ℤ)) (b : Block L) : Block A := by
  have hu : Function.Injective (W.subtype.restrictScalars ℤ) := W.subtype_injective
  have f (x : V) (h : x ∈ L) : ∃ y : W, x = y := by
    rw [e] at h
    obtain ⟨y,_,rfl⟩ := h
    exact ⟨y,rfl⟩
  cases b with
  | line x hx =>
    obtain ⟨u,rfl⟩ := f x (Submodule.subset_span (by simp))
    have he : A = Submodule.span ℤ ({u} : Set W) :=
      Submodule.map_injective_of_injective hu (by rw [← e,Submodule.map_span,Set.image_singleton]; rfl)
    rw [he]
    exact .line _ (fun h => hx (by rw [h]; rfl))
  | triangular r x y h hx hy hxy =>
    obtain ⟨u,rfl⟩ := f x (Submodule.subset_span (by simp))
    obtain ⟨v,rfl⟩ := f y (Submodule.subset_span (by simp))
    have he : A = Submodule.span ℤ ({u,v} : Set W) :=
      Submodule.map_injective_of_injective hu (by
        rw [← e,Submodule.map_span,Set.image_insert_eq,Set.image_singleton]; rfl)
    rw [he]
    exact .triangular _ _ _ h hx hy hxy
  | checkerboard r x a b c h hx ha hb hc hxa hxb hxc hab hac hbc =>
    obtain ⟨w,rfl⟩ := f x (Submodule.subset_span (by simp))
    obtain ⟨u,rfl⟩ := f a (Submodule.subset_span (by simp))
    obtain ⟨v,rfl⟩ := f b (Submodule.subset_span (by simp))
    obtain ⟨z,rfl⟩ := f c (Submodule.subset_span (by simp))
    have he : A = Submodule.span ℤ ({w,u,v,z} : Set W) :=
      Submodule.map_injective_of_injective hu (by
        simp only [← e,Submodule.map_span,Set.image_insert_eq,Set.image_singleton]; rfl)
    rw [he]
    exact .checkerboard _ _ _ _ _ h hx ha hb hc hxa hxb hxc hab hac hbc
end FlatBlocks
end
end PolarHeat
