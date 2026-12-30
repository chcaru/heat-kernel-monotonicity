/-
An arbitrary integral word translates exactly when it is even or all singles split off.
-/
import PolarHeat.ComponentSums

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {ξ w : V}

namespace Flips

variable [Fintype ι]

theorem component_parity (p : Periods R L Q) (hi : isolated R i) (n : ι → ℤ) :
    (∑ j ∈ component R L i, n j • axis R j) ∈ L ↔
      axis R i ∈ L ∨ Even (∑ j ∈ component R L i, n j) := by
  have hc := component_coset p hi n
  constructor
  · intro hw
    by_cases h : axis R i ∈ L
    · exact Or.inl h
    have he := L.sub_mem hw hc
    rw [sub_sub_cancel] at he
    obtain ⟨b,hb⟩ := period_even (twice p i) h he
    exact Or.inr ⟨b,by rw [hb,two_mul]⟩
  intro hw
  have ha : (∑ j ∈ component R L i, n j) • axis R i ∈ L := by
    rcases hw with h|⟨b,hb⟩
    · exact L.smul_mem _ h
    rw [hb,← mul_two,mul_smul]
    exact L.smul_mem _ (twice p i)
  simpa using L.add_mem hc ha

end Flips
end
end PolarHeat.Deck
