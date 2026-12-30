/-
Coroot periods respect the orthogonal projection to each root component.
-/
import PolarHeat.IndependentProjection
import PolarHeat.RootRestriction

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open Submodule
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {S : Submodule ℝ V} {x y : V}

namespace Deck

open PDE
variable {ι : Type} {R : ι → Factor V} {Q : Submodule ℤ V} {i j : ι}

variable [FiniteDimensional ℝ V]

lemma coroot_projection (i : ι) :
    IndependentPeriods (corootSpan R) (block R i) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,rfl⟩ := hv
    by_cases he : linked R i j
    · have hm : corootOf (R j).a ∈ block R i := (block R i).smul_mem _ he.mem
      rw [starProjection_eq_self_iff.mpr hm]
      exact subset_span (Set.mem_range_self _)
    have hm : corootOf (R j).a ∈ (block R i)ᗮ := by
      apply Submodule.smul_mem
      exact fun _ hx => block_orthogonal he hx (linked.refl R j).mem
    rw [((block R i).starProjection_apply_eq_zero_iff).mpr hm]
    exact Submodule.zero_mem _
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add];exact Submodule.add_mem _ ha hb
  | smul n _ _ ha => rw [map_zsmul];exact Submodule.smul_mem _ n ha

end Deck
end
end PolarHeat
