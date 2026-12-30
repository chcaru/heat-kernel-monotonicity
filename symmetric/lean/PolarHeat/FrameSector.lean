/-
Describe a sector purely in terms of the exponential's Jacobi frame.
-/
import PolarHeat.SideResolution
import PolarHeat.RootFrame

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open Submodule PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} {S : Submodule ℝ V} {x y : V}

variable {ι : Type} [Fintype ι] {Q : ι → Factor V}

/-- The flat directions of a sector and every root space belonging to it. -/
def JacobiFrame.sector (J : JacobiFrame Q) (S : Submodule ℝ V) : Submodule ℝ J.E :=
  Submodule.span ℝ {w | (∃ x ∈ S, J.axis x = w) ∨ ∃ i, (Q i).a ∈ S ∧ w ∈ J.root i}

namespace SymmetricPair
variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) [FiniteDimensional ℝ T] {F : Submodule ℝ T}
    (h : M.Flat F) [Fintype (M.Root F)] {D : Submodule ℝ F}

theorem frame_sector (p : M.Partition h D) :
    (M.frame h).sector D = M.side D := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w (⟨x,hx,rfl⟩|⟨j,hj,hw⟩)
    · exact (M.side_axis h).mpr hx
    have hi : M.weight h j ∈ D := by
      rw [← M.normalization]
      exact D.smul_mem _ hj
    exact M.side_root h hi hw
  intro w hw
  refine M.side_induction h p (P := fun z => z ∈ (M.frame h).sector D) ?_ ?_ ?_ hw
  · intro v hv
    exact Submodule.subset_span (.inl ⟨v,hv,rfl⟩)
  · intro j hj z hz
    exact Submodule.subset_span (.inr ⟨j,D.smul_mem _ hj,hz⟩)
  exact fun _ _ hx hy => Submodule.add_mem _ hx hy

end SymmetricPair
end
end PolarHeat
