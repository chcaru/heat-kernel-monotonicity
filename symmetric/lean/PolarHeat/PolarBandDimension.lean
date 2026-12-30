/-
Exact multiplicities and orthogonality of the Hilbert subspaces from classical eigenfunctions.
-/
import PolarHeat.PolarBand

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

variable {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open MeasureTheory Module
open scoped InnerProductSpace
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ] {n : ι → ℕ} {s : ℝ}

namespace Average
variable (b : Average L μ K)
include b

variable [FiniteDimensional ℝ V] {X Y Z : Lp ℂ 2 μ}

theorem bands_orthogonal (p : CentralForm R L) (hn : Natural R n)
    (hx : X ∈ b.band R n t) (hy : Y ∈ b.band R n s) (he : t ≠ s) : ⟪X,Y⟫_ℂ = 0 := by
  obtain ⟨F,hf,rfl⟩ := b.mem_band.mp hx
  obtain ⟨G,hg,rfl⟩ := b.mem_band.mp hy
  rw [b.inner_lift]
  exact b.orthogonal_eigen p hn hg hf.conj he.symm

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem band_dimension (p : CentralForm R L) (f : Dynkin.Oriented R q)
    (hn : Natural R n) (t : ℝ) :
    FiniteDimensional ℂ (b.band R n t) ∧
    finrank ℂ (b.band R n t) = (Level R L q t).ncard := by
  letI := group.finite p
  letI : Fintype (group R) := Fintype.ofFinite _
  obtain ⟨P⟩ := make_family p f
  obtain ⟨di,_,hd⟩ := P.complete p f hn t
  exact ⟨LinearMap.finiteDimensional_range (b.subspaceMap R n t),
    (LinearMap.finrank_range_of_inj (b.subspace_injective p n t)).trans hd⟩

theorem band_finite (p : CentralForm R L) (w : Weyl R) (hn : Natural R n) (t : ℝ) :
    FiniteDimensional ℂ (b.band R n t) := by
  obtain ⟨q,f⟩ := (Dynkin.arrangement p w).orient
  exact (b.band_dimension p f hn t).1

end Average

end
end PolarHeat.Harmonic
