/-
Self-adjointness, exact spectrum, complete eigenspaces and multiplicities for the radial operator.
-/
import PolarHeat.PolarResolvent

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

theorem operator_theorem (p : CentralForm R L) (f : Dynkin.Oriented R q)
    (hn : Natural R n) :
    (∀ X Y Z, (X,Y) ∈ b.operatorGraph R n → (X,Z) ∈ b.operatorGraph R n → Y = Z) ∧
    (∀ X ∈ b.hilbert R n, ∀ Y ∈ b.hilbert R n,
      (X,Y) ∈ b.operatorGraph R n ↔
      ∀ U W, (U,W) ∈ b.operatorGraph R n → ⟪W,X⟫_ℂ = ⟪U,Y⟫_ℂ) ∧
    (∀ z : ℂ, ¬ RegularPoint (b.hilbert R n) (b.operatorGraph R n) z ↔
      ∃ v ∈ Weights R L q, (rate (‖v‖^2 + ⟪rho R q,v⟫) : ℂ) = z) ∧
    (∀ t : ℝ, {X | (X,(t:ℂ) • X) ∈ b.operatorGraph R n} = (b.band R n t : Set (Lp ℂ 2 μ)) ∧
      FiniteDimensional ℂ (b.band R n t) ∧
      finrank ℂ (b.band R n t) = (Level R L q t).ncard) ∧
    (⨆ t, b.band R n t).topologicalClosure = b.hilbert R n := by
  have d := b.diagonal p f.inv hn
  refine ⟨?_,?_,b.operator_spectrum p f hn,?_,d.total⟩
  · rw [b.operator_eq p f.inv hn]
    exact fun _ _ _ => d.unique
  · rw [b.operator_eq p f.inv hn]
    exact fun _ hx _ hy => d.selfadjoint hx hy
  intro t
  refine ⟨?_,b.band_dimension p f hn t⟩
  rw [b.operator_eq p f.inv hn]
  exact Set.ext (d.eigen t)

end Average

end
end PolarHeat.Harmonic
