/-
Every discrete additive subgroup is recovered by its integral characters, also in a proper subspace.
-/
import PolarHeat.IntegralBidual

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Module
variable [FiniteDimensional ℝ V]

theorem bidual (L : Submodule ℤ V) [DiscreteTopology L]
    (h : ∀ z, integerOn L z → ∃ k : ℤ, ⟪z,x⟫ = k) : x ∈ L := by
  let S := Submodule.span ℝ (L : Set V)
  let B := ZLattice.comap ℝ L S.subtype
  haveI : DiscreteTopology B := ZLattice.comap_discreteTopology ℝ L
    S.subtype.continuous_of_finiteDimensional S.subtype_injective
  haveI : IsZLattice ℝ B := by
    constructor
    rw [show (B : Set S) = S.subtype ⁻¹' (L : Set V) from rfl,
      Submodule.span_preimage_eq (Submodule.nonempty L)]
    · exact top_unique (fun v _ => v.property)
    rw [Submodule.range_subtype]
    exact Submodule.subset_span
  let v : S := ⟨x,bidual_span L h⟩
  change v ∈ B
  apply bidual_full B
  intro z hz
  refine h z.val fun y hy => ?_
  let w : S := ⟨y,Submodule.subset_span hy⟩
  exact hz w hy

theorem separate_integral (L : Submodule ℤ V) [DiscreteTopology L] (h : x ∉ L) :
    ∃ z, integerOn L z ∧ ¬ ∃ k : ℤ, ⟪z,x⟫ = k := by
  by_contra! hn
  exact h (bidual L hn)

end
end PolarHeat.Harmonic
