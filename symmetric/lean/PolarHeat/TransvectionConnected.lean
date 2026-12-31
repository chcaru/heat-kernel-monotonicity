/-
Connectedness of the full transvection group in the pointwise topology.
-/
import PolarHeat.TransvectionComponent

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace PointReflections

theorem connected (h : PointReflections S) [PreconnectedSpace A] :
    IsConnected (transformations S) := by
  have hh (e : A ≃ᵢ A) (he : e ∈ transvections S) :
      ⇑e ∈ component S ∧ ⇑(e⁻¹) ∈ component S := by
    induction he using Subgroup.closure_induction with
    | mem e he =>
      obtain ⟨a,b,rfl⟩ := he
      have hv (u : A) : (S u)⁻¹ = S u := by
        ext z
        apply (S u).injective
        rw [IsometryEquiv.apply_inv_self,h.twice u]
      rw [mul_inv_rev,hv,hv]
      exact ⟨h.pairs _ _,h.pairs _ _⟩
    | one =>
      rw [inv_one]
      exact ⟨unit_mem _,unit_mem _⟩
    | mul e g he hg u v =>
      rw [mul_inv_rev]
      exact ⟨mul_mem hg u.1 v.1,mul_mem (Subgroup.inv_mem _ he) v.2 u.2⟩
    | inv e _ u =>
      rw [inv_inv]
      exact u.symm
  have eq : transformations S = component S := by
    refine Set.Subset.antisymm ?_ (connectedComponentIn_subset _ _)
    rintro _ ⟨e,he,rfl⟩
    exact (hh e he).1
  rw [eq]
  exact ⟨⟨_,unit_mem S⟩,isPreconnected_connectedComponentIn⟩

end PointReflections
end
end PolarHeat.Riemann
