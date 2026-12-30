/-
An ambient isometry taking a maximal flat into a flat carries it onto that flat.
-/
import PolarHeat.EuclideanImages
import PolarHeat.FlatCompact

open Filter Metric Set
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

namespace Riemann
variable {X V : Type} [MetricSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → X} {x : X} {S : Set X}

lemma FlatImage.nonempty (h : FlatImage S) : S.Nonempty := by
  obtain ⟨W,_,_,_,f,_,rfl⟩ := h
  exact ⟨_,mem_range_self (0:W)⟩

lemma FlatImage.map (h : FlatImage S) (e : X ≃ᵢ X) : FlatImage (e '' S) := by
  obtain ⟨W,_,_,_,f,hf,rfl⟩ := h
  refine ⟨W,inferInstance,inferInstance,inferInstance,e ∘ f,?_,range_comp _ _⟩
  intro x
  obtain ⟨r,hr,he⟩ := hf x
  exact ⟨r,hr,fun a ha b hb => (e.dist_eq _ _).trans (he a ha b hb)⟩

theorem MaximalFlat.congr {U : Set X} (h : MaximalFlat S) (hu : FlatImage U)
    (e : X ≃ᵢ X) (he : MapsTo e S U) : Nonempty (S ≃ᵢ U) := by
  have hs : S ⊆ e.symm '' U := fun x hx => ⟨_,he hx,e.symm_apply_apply _⟩
  have hi := h.2 _ (hu.map e.symm) hs
  let g : S → U := fun x => ⟨e x,he x.property⟩
  have hg : Function.Surjective g := by
    rintro ⟨y,hy⟩
    exact ⟨⟨e.symm y,hi (mem_image_of_mem _ hy)⟩,Subtype.ext (e.apply_symm_apply y)⟩
  exact compare_quotients (f := id) Function.surjective_id hg
    (fun x y => (e.dist_eq x y).symm)
end Riemann
end
end PolarHeat
