/-
On the compact product cover each curved leaf has precisely coroot periods.
-/
import PolarHeat.CorootSubspace

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

open Submodule
variable [FiniteDimensional ℝ V] {S : Submodule ℝ V}

omit [FiniteDimensional ℝ V] in
lemma component_curved (R : ι → Factor V) (i : ι) : block R i ≤ curved R := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,_,rfl⟩
  exact subset_span (Set.mem_range_self _)

theorem Uncoupled.periods (h : Uncoupled R L) (p : CentralForm R L)
    (he : S = block R i) : periodsIn L S = corootSpan (rootsIn R S) := by
  subst S
  refine le_antisymm ?_ (central_restrict p _).lower
  intro x hx
  have hx' : x.val ∈ compactPeriods R L := (show L = compactPeriods R L from h).le hx
  obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp hx'
  have hh : w ∈ (block R i)ᗮ := fun _ hy => hw.2 _ (component_curved R i hy)
  rw [← project_mem x,← he,map_add,project_away hh,add_zero]
  exact project_coroot i hv

end
end PolarHeat.Deck
