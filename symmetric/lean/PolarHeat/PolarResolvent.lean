/-
Full complex spectrum of the closed invariant polar operator, expressed in dominant-weight coordinates.
-/
import PolarHeat.ClosedPolarGraph
import PolarHeat.DiagonalSpectrum
import PolarHeat.DominanceStrict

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

variable [DiscreteTopology L] [IsZLattice ℝ L]

lemma nonempty_band (p : CentralForm R L) (f : Dynkin.Oriented R q)
    (hn : Natural R n) (t : ℝ) :
    b.band R n t ≠ ⊥ ↔ (Level R L q t).Nonempty := by
  obtain ⟨_,he⟩ := b.band_dimension p f hn t
  rw [← Set.ncard_pos (level_finite ..),← he,Nat.pos_iff_ne_zero]
  exact not_congr Submodule.finrank_eq_zero.symm

theorem discrete (p : CentralForm R L) (f : Dynkin.Oriented R q) (hn : Natural R n) :
    DiscreteLevels (b.band R n) := by
  intro B
  refine ((finite_sublevel R L (B / (2*π)^2)).image (fun v => rate (energy R v))).subset ?_
  rintro t ⟨hh,ht⟩
  obtain ⟨u,hu,rfl⟩ := (b.nonempty_band p f hn t).mp hh
  refine ⟨u,⟨hu.1,(le_div_iff₀ (by positivity : 0 < (2*π)^2)).mpr ?_⟩,rfl⟩
  rw [mul_comm]
  exact ht

theorem operator_spectrum (p : CentralForm R L) (f : Dynkin.Oriented R q) (hn : Natural R n)
    (z : ℂ) : ¬ RegularPoint (b.hilbert R n) (b.operatorGraph R n) z ↔
      ∃ v ∈ Weights R L q, (rate (‖v‖^2 + ⟪rho R q,v⟫) : ℂ) = z := by
  rw [b.operator_eq p f.inv hn,(b.diagonal p f.inv hn).spectrum (b.discrete p f hn)]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨v,hv,rfl⟩ := (b.nonempty_band p f hn t).mp ht
    exact ⟨v,hv,by rw [hv.2.energy_eq f]⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨rate (energy R v),(b.nonempty_band p f hn _).mpr ⟨v,hv,rfl⟩,by rw [hv.2.energy_eq f]⟩

end Average

end
end PolarHeat.Harmonic
