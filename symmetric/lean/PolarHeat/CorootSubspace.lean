/-
The projected coroot group is exactly the coroot group computed in the root component.
-/
import PolarHeat.CorootProjection
import PolarHeat.ProductPeriods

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

lemma project_away (h : x ∈ Sᗮ) : S.orthogonalProjectionOnto x = 0 :=
  Subtype.ext ((S.starProjection_apply_eq_zero_iff).mpr h)

lemma project_mem (x : S) : S.orthogonalProjectionOnto x = x :=
  Subtype.ext (starProjection_eq_self_iff.mpr x.2)

theorem project_coroot (i : ι) (hx : x ∈ corootSpan R) :
    (block R i).orthogonalProjectionOnto x ∈ corootSpan (rootsIn R (block R i)) := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,rfl⟩ := hv
    by_cases he : linked R i j
    · let a : Members R (block R i) := ⟨j,he.mem⟩
      let y := corootOf (rootsIn R (block R i) a).a
      change (block R i).orthogonalProjectionOnto y.val ∈ _
      rw [project_mem]
      exact subset_span (Set.mem_range_self a)
    have hm : corootOf (R j).a ∈ (block R i)ᗮ := by
      apply Submodule.smul_mem
      exact fun _ hy => block_orthogonal he hy (linked.refl R j).mem
    rw [project_away hm]
    exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul n _ _ ha => rw [map_zsmul]; exact Submodule.smul_mem _ n ha

end
end PolarHeat.Deck
