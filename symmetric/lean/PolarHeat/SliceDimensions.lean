/-
The moving space has dimension greater than the moving part of the flat, and restriction strictly lowers dimension.
-/
import PolarHeat.MovingDirections

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Set Module PolarQuotient

variable {M}
namespace Slice
variable {F : Submodule ℝ T} {y : H} (s : M.Slice F y)

variable [FiniteDimensional ℝ T] (h : M.Flat F)
include s h

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]

lemma no_fixed (hv : v ∈ s.crossSection) (hc : ∀ w ∈ s.space, Commute (M.P v) (M.P w)) :
    v = 0 := by
  have he : v ∈ s.fixedSpace :=
    ⟨s.axis hv.1,fun _ hu => s.central_fixed h hv.1 hc hu⟩
  exact (Submodule.disjoint_def.mp s.fixedSpace.orthogonal_disjoint _ he hv.2)

theorem restrict_lt (a : F) (ha : (a:T) ∈ s.crossSection) (hn : (a:T) ≠ 0) :
    finrank ℝ (s.restrict h a).space < finrank ℝ s.space := by
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge inf_le_left (fun he => hn (s.no_fixed h ha fun w hw =>
    (show Commute (M.P w) (M.P a) from (he hw).2).symm))

omit h [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)] in
lemma fixed_sup : s.fixedSpace ⊔ s.moving = s.space := by
  have he : s.fixedSpace ≤ s.space := fun _ hv => hv.1
  rw [moving,inf_comm,← sup_inf_assoc_of_le _ he,
    Submodule.sup_orthogonal_of_hasOrthogonalProjection,top_inf_eq]

lemma dimension_gap (hd : 0 < finrank ℝ s.crossSection) :
    finrank ℝ s.crossSection < finrank ℝ s.moving := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge s.cross_le fun he => ?_
  have hs : s.space ≤ F := by
    rw [← s.fixed_sup]
    exact sup_le (s.fixed_le h) (he.trans inf_le_left)
  obtain ⟨v,hv⟩ := finrank_pos_iff_exists_ne_zero.mp hd
  exact hv (Subtype.ext (s.no_fixed h v.property fun w hw => h.abelian _ v.property.1 w (hs hw)))
end Slice
end SymmetricPair
end
end PolarHeat
