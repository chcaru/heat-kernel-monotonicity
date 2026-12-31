/-
The pointwise space of transvections and the identity component of the generating reflections.
-/
import PolarHeat.PointReflections

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace PointReflections

def transformations (S : A → A ≃ᵢ A) : Set (A → A) :=
  {v | ∃ e ∈ transvections S, v = e}

def component (S : A → A ≃ᵢ A) := connectedComponentIn (transformations S) id

lemma unit_mem (S : A → A ≃ᵢ A) : id ∈ component S :=
  mem_connectedComponentIn ⟨1,Subgroup.one_mem _,rfl⟩

lemma pairs (h : PointReflections S) [PreconnectedSpace A] (x y : A) :
    ⇑(S x * S y) ∈ component S := by
  let f : A → A → A := fun a z => S a (S y z)
  have hc : Continuous f := continuous_pi (fun z => h.varies (S y z))
  have hi : id ∈ Set.range f := ⟨y,funext (fun z => h.twice y z)⟩
  apply (isPreconnected_range hc).subset_connectedComponentIn hi _ (show _ ∈ Set.range f from
    ⟨x,rfl⟩)
  rintro _ ⟨a,rfl⟩
  exact ⟨_,Subgroup.subset_closure ⟨a,y,rfl⟩,rfl⟩

lemma mul_mem {e g : A ≃ᵢ A} (hg : g ∈ transvections S)
    (a : ⇑e ∈ component S) (b : ⇑g ∈ component S) : ⇑(e * g) ∈ component S := by
  let f : (A → A) → A → A := fun u z => u (g z)
  have hc : Continuous f := continuous_pi (fun z => continuous_apply (g z))
  have ht : IsPreconnected (component S) := isPreconnected_connectedComponentIn
  have hu := ht.union (⇑g) b (show ⇑g ∈ f '' component S from
    ⟨id,unit_mem S,rfl⟩) (ht.image f hc.continuousOn)
  have hs : component S ⊆ transformations S := connectedComponentIn_subset _ _
  apply hu.subset_connectedComponentIn (Or.inl (unit_mem S)) _ (Or.inr ⟨_,a,rfl⟩)
  rintro _ (ha|⟨v,hv,rfl⟩)
  · exact hs ha
  obtain ⟨u,hu,rfl⟩ := hs hv
  exact ⟨_,Subgroup.mul_mem _ hu hg,rfl⟩

end PointReflections
end
end PolarHeat.Riemann
