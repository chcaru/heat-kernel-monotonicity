/-
Each period projection and each root stays in its designated sector.
-/
import PolarHeat.IndependentPeriods
import PolarHeat.IndependentProjection

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open Submodule
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} {S : Submodule ℝ V} {x y : V}

namespace Deck.Decomposition
open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    (d : Decomposition R L) (i : Piece R L)
include d

omit [FiniteDimensional ℝ V] [Fintype ι] in
theorem complementary {i j : Piece R L} (hne : i ≠ j) : j.val ≤ i.valᗮ :=
  fun y hy x hx => d.orthogonal _ i.property _ j.property (fun e => hne (Subtype.ext e))
    x hx y hy

omit [Fintype ι] in
theorem projected : IndependentPeriods L i.val := by
  intro z hz
  obtain ⟨w,hw,he⟩ := d.project hz i
  have hi : z-w ∈ i.valᗮ := by
    intro v hv
    rw [inner_sub_right,he v hv,sub_self]
  have hh := (i.val.starProjection_apply_eq_zero_iff).mpr hi
  rw [map_sub,starProjection_eq_self_iff.mpr (show w ∈ i.val from hw.2),sub_eq_zero] at hh
  rw [hh]
  exact hw.1

omit [FiniteDimensional ℝ V] [Fintype ι] in
theorem separates (a : ι) : (R a).a ∈ i.val ∨ (R a).a ∈ i.valᗮ := by
  let j : Piece R L := ⟨_,sector_in R L a⟩
  have hm : (R a).a ∈ j.val := (together.refl R L a).mem
  by_cases hi : i = j
  · exact .inl (hi.symm ▸ hm)
  exact .inr (d.complementary hi hm)

omit [FiniteDimensional ℝ V] [Fintype ι] in
theorem span : (⨆ i : Piece R L, i.val) = ⊤ := by
  rw [iSup_subtype]
  exact d.full

end Deck.Decomposition
end
end PolarHeat
