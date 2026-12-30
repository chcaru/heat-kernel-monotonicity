/-
The subgroup correspondence for lattices, with the map on representatives.
-/
import PolarHeat.CoweightLattice

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

namespace Alcove

variable {P : Submodule ℤ V}

/-- The group of coweights modulo the coroot periods. -/
abbrev Center (R : ι → Factor V) :=
  (coweights R) ⧸ (corootSpan R).comap (coweights R).subtype

def interval (h : L ≤ P) : Set.Ici (L.comap P.subtype) ≃o Set.Icc L P where
  toFun B := ⟨B.val.map P.subtype,
    fun v hv => ⟨⟨v,h hv⟩,B.property (show (⟨v,h hv⟩ : P) ∈ L.comap P.subtype from hv),rfl⟩,
    Submodule.map_subtype_le _ _⟩
  invFun D := ⟨D.val.comap P.subtype,Submodule.comap_mono D.property.1⟩
  left_inv B := Subtype.ext (Submodule.comap_map_eq_of_injective P.subtype_injective B.val)
  right_inv D := Subtype.ext ((Submodule.map_comap_subtype _ _).trans (inf_eq_right.mpr D.property.2))
  map_rel_iff' := by
    intro A B
    change A.val.map P.subtype ≤ B.val.map P.subtype ↔ A.val ≤ B.val
    refine ⟨fun h => ?_,Submodule.map_mono⟩
    have hi := Submodule.comap_mono (f := P.subtype) h
    simpa only [Submodule.comap_map_eq_of_injective P.subtype_injective] using hi

def subgroups (h : L ≤ P) : AddSubgroup (P ⧸ L.comap P.subtype) ≃o Set.Icc L P :=
  AddSubgroup.toIntSubmodule.trans ((L.comap P.subtype).comapMkQRelIso.trans (interval h))

omit [InnerProductSpace ℝ V] in
theorem subgroups_mem (h : L ≤ P) (H : AddSubgroup (P ⧸ L.comap P.subtype)) (v : P) :
    v.val ∈ (subgroups h H).val ↔ (L.comap P.subtype).mkQ v ∈ H := by
  change v.val ∈ Submodule.map P.subtype
    ((AddSubgroup.toIntSubmodule H).comap (L.comap P.subtype).mkQ) ↔ _
  refine ⟨?_,fun hv => ⟨v,hv,rfl⟩⟩
  rintro ⟨w,hw,he⟩
  obtain rfl := P.subtype_injective (show P.subtype w = P.subtype v from he)
  exact hw

end Alcove

end
end PolarHeat.Harmonic
