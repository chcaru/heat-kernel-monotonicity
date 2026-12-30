/-
Construct the triangular eigenpolynomial at every dominant integral frequency.
-/
import PolarHeat.PositiveResolvent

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

/-- Normalized by the orbit average. Multiplying by the orbit size gives leading
coefficient one on every distinct exponential in the top orbit. -/
structure Polynomial (R : ι → Factor V) [Fintype (group R)] (L : Submodule ℤ V)
    (q v : V) (A : Functional V) : Prop where
  dual : integerOn L v
  chamber : Dominant R q v
  triangular : ∃ B, PositiveSum R (lowerSet R L q v) B ∧ A = average R v + B
  equation : Solve R (energy R v) A 0

theorem polynomial_exists (p : CentralForm R L) (f : Oriented R q)
    (hv : integerOn L v) (hd : Dominant R q v) : ∃ A, Polynomial R L q v A := by
  have hh : Below R q v v := hd.lower p f hv
  have hi (j : Interior R v) : node R v j ∈ lowerSet R L q v :=
    ⟨node_integral p hv j,hh.node p f hv j,node_energy p f.inv j⟩
  obtain ⟨B,hb,hs⟩ := collect_solutions (u := v) (fun j => resolvent p f (hi j))
  refine ⟨average R v + B,hv,hd,⟨B,hb,rfl⟩,?_⟩
  simpa using hs.extend p f.inv hv

omit [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem Polynomial.positive (h : Polynomial R L q v A) :
    0 < A (fun _ => 1) := by
  obtain ⟨B,hb,rfl⟩ := h.triangular
  rw [LinearMap.add_apply,average_const]
  exact add_pos_of_pos_of_nonneg zero_lt_one (hb.nonneg fun x _ => by rw [average_const];norm_num)

end
end PolarHeat.Harmonic
