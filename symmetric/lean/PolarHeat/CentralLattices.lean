/-
Every intermediate group is a full lattice in the irreducible case.
-/
import PolarHeat.AlcoveVertices
import PolarHeat.CompactPeriods
import PolarHeat.Dual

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

variable [Fintype ι]

variable [FiniteDimensional ℝ V]

theorem coweights_eq (f : Dynkin.Frame R q) [DecidableEq (Vertex R q)] :
    coweights R = periods (reciprocal (basis f)) := by
  have he (i : Vertex R q) : reciprocal (basis f) i = omega f i := by
    simp [reciprocal,omega]
  apply le_antisymm
  · intro x hx
    rw [← dual_expansion f x]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨k,hk⟩ := pairing hx i.property.1.1
    rw [hk,Int.cast_smul_eq_zsmul,← he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [he]
  exact omega_mem f i

lemma discrete (f : Dynkin.Frame R q) (p : CentralForm R L) : DiscreteTopology L := by
  classical
  have hd := included p
  rw [coweights_eq f] at hd
  exact Deck.discrete_subgroup hd

omit [FiniteDimensional ℝ V] in
theorem lattice [DiscreteTopology L] (f : Dynkin.Frame R q) (p : CentralForm R L) :
    IsZLattice ℝ L := by
  constructor
  apply top_unique
  rw [← f.full,Deck.curved,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have h : corootOf (R i).a ∈ Submodule.span ℝ (L : Set V) :=
    Submodule.subset_span (coroot_le.mp p.lower i)
  have hn := norm_pos_iff.mpr (p.nonzero i)
  rw [corootOf,Submodule.smul_mem_iff _ (by positivity : (2/‖(R i).a‖^2:ℝ) ≠ 0)] at h
  exact h

end Alcove

end
end PolarHeat.Harmonic
