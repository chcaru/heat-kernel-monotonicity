/-
Explicit dominant-weight conclusions for an unrestricted family of complex-valued functions.
-/
import PolarHeat.FirstPolynomial
import PolarHeat.ConjugatePolynomials
import PolarHeat.DominanceStrict

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable [FiniteDimensional ℝ V] {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open Dynkin Module MeasureTheory
open scoped NNReal

variable [Fintype (group R)] {n : ι → ℕ} {τ : Type} {D : Spectrum V τ}

/-- Public conclusions about the invariant differential equation. The family U is a
function of the weight and the flat coordinate, with no conditions in its type. -/
structure PolynomialBasis (R : ι → Factor V) [Fintype (group R)] (L : Submodule ℤ V)
    (q : V) (U : V → V → ℂ) : Prop where
  diagonal : ∀ u ∈ Weights R L q, energy R u = ‖u‖^2 + ⟪rho R q,u⟫
  solution : ∀ u ∈ Weights R L q, ComplexEigen R L (rate (energy R u)) (U u)
  pole : ∀ u ∈ Weights R L q, 0 < (U u 0).re ∧ (U u 0).im = 0
  expansion : ∀ u ∈ Weights R L q, ∃ s : Finset V, (s : Set V) ⊆ LowerDominant R L q u ∧
      ∃ c : s → ℝ≥0, U u = orbitSum R u + ∑ i : s, c i • orbitSum R i.val
  first : ∀ u, MinimumWeight R L q u → ∃ a : ℝ, 0 ≤ a ∧ ∀ x, U u x = orbitSum R u x + a
  conjugate : ∀ u ∈ Weights R L q, ∀ v ∈ Weights R L q, v ∈ orbit R (-u) → star (U u) = U v
  independent : ∀ t, LinearIndependent ℂ (fun i : Level R L q t => U i.val)
  complete : ∀ t, FiniteDimensional ℂ (eigenspace R L t) ∧
    Submodule.span ℂ (Set.range fun i : Level R L q t => U i.val) = eigenspace R L t ∧
    finrank ℂ (eigenspace R L t) = (Level R L q t).ncard

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem Family.basis (P : Family R L q) (p : CentralForm R L)
    (f : Oriented R q) (hn : Natural R n) : PolynomialBasis R L q P.poly where
  diagonal _ hu := hu.2.energy_eq f
  solution _ hu := eigenspace_mem.mp (P.member p hu)
  pole _ hu := (P.spec _ hu).monic_positive
  expansion _ hu := (P.spec _ hu).expansion p f
  first _ hu := P.minimum p f hu
  conjugate _ hu _ hv ho := P.conjugate p f hn hu hv ho
  independent := P.independent p f
  complete := P.complete p f hn

end
end PolarHeat.Harmonic
