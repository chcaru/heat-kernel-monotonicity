/-
Orthogonality of the monic polar polynomials in distinct root-lattice cosets, including tied levels.
-/
import PolarHeat.DifferentCharacters
import PolarHeat.PolynomialCharacter

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

variable [FiniteDimensional ℝ V] {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open MeasureTheory Module
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ] {n : ι → ℕ} {s : ℝ}

namespace Average
variable (b : Average L μ K)
include b

variable [Fintype (group R)] [DiscreteTopology L] [IsZLattice ℝ L]

theorem distinct_cosets (p : CentralForm R L) (hq : Dynkin.Oriented R q)
    (P : Family R L q) (hu : u ∈ Weights R L q) (hv : v ∈ Weights R L q)
    (he : u-v ∉ rootLattice R) (n : ι → ℕ) :
    pair μ R n (P.poly u) (fun x => star (P.poly v x)) = 0 := by
  letI := root_discrete p
  obtain ⟨z,hz,hh⟩ := separate_integral _ he
  exact b.orthogonal_character p (eigenspace_mem.mp (P.member p hu))
    (eigenspace_mem.mp (P.member p hv)) hz
    ((P.spec _ hu).character p hq hu hz) ((P.spec _ hv).character p hq hv hz) hh n

end Average

end
end PolarHeat.Harmonic
