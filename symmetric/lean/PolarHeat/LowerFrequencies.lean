/-
Cardinality of the integral energy sublevel is a decreasing natural measure of recursion.
-/
import PolarHeat.StringEquation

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

def countBelow (R : ι → Factor V) (L : Submodule ℤ V) (u : V) :=
  {x | integerOn L x ∧ energy R x ≤ energy R u}.ncard

omit [Fintype (group R)] in
lemma count_lt (hu : integerOn L u) (h : energy R x < energy R u) :
    countBelow R L x < countBelow R L u := by
  refine Set.ncard_lt_ncard ⟨fun v hv => ⟨hv.1,hv.2.trans h.le⟩,?_⟩ (finite_sublevel R L _)
  exact fun e => h.not_ge (e (show u ∈ {x | integerOn L x ∧ energy R x ≤ energy R u}
    from ⟨hu,le_rfl⟩)).2

def lowerSet (R : ι → Factor V) (L : Submodule ℤ V) (q v : V) : Set V :=
  {x | integerOn L x ∧ Below R q x v ∧ energy R x < energy R v}

omit [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] [Fintype (group R)] in
lemma lower_node (p : CentralForm R L) (f : Oriented R q)
    (h : u ∈ lowerSet R L q v) (j : Interior R u) :
    node R u j ∈ lowerSet R L q v :=
  ⟨node_integral p h.1 j,h.2.1.node p f h.1 j,(node_energy p f.inv j).trans h.2.2⟩

end
end PolarHeat.Harmonic
