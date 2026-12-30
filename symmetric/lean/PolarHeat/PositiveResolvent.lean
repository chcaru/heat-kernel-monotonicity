/-
The resolvent on strictly lower frequencies has a finite nonnegative expansion.
-/
import PolarHeat.LowerFrequencies

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable {A B C D : Functional V} {g h : V → ℝ}

variable [Fintype (group R)] [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]

omit [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem collect_solutions {S : Set V}
    (h : ∀ j : Interior R u, ∃ A, PositiveSum R S A ∧
      Solve R e A (average R (node R u j))) :
    ∃ A, PositiveSum R S A ∧ Solve R e A (nextTerms R u) := by
  choose F hf hs using h
  refine ⟨∑ j, coeff R u j • F j,PositiveSum.sum _ _ ?_,?_⟩
  · exact fun j _ => .scale _ (coeff_nonneg _) (hf j)
  exact Solve.sum _ (fun j => coeff R u j • average R (node R u j))
    (fun j => (hs j).scale _)

theorem resolvent (p : CentralForm R L) (f : Oriented R q)
    (h : u ∈ lowerSet R L q v) :
    ∃ A, PositiveSum R (lowerSet R L q v) A ∧ Solve R (energy R v) A (average R u) := by
  suffices ∀ n, ∀ y ∈ lowerSet R L q v, countBelow R L y = n →
      ∃ A, PositiveSum R (lowerSet R L q v) A ∧ Solve R (energy R v) A (average R y)
    from this _ u h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro y hy rfl
    obtain ⟨F,hf,hs⟩ := collect_solutions (R := R) (u := y) (fun j =>
      ih _ (count_lt hy.1 (node_energy p f.inv j)) _ (lower_node p f hy j) rfl)
    have hd := sub_pos.mpr hy.2.2
    refine ⟨(energy R v - energy R y)⁻¹ • (average R y + F),
      .scale _ (inv_pos.mpr hd).le (.add (.basic hy) hf),?_⟩
    have he := (hs.extend p f.inv hy.1).scale (energy R v - energy R y)⁻¹
    rwa [inv_smul_smul₀ hd.ne'] at he

end
end PolarHeat.Harmonic
