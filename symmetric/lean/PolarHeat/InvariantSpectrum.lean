/-
Statements for the spectral lemma and its uniform tail, with explicit existence and normalization.
-/
import PolarHeat.OperatorFormula
import PolarHeat.ActiveLevels
import PolarHeat.MinimumWeight
import PolarHeat.UniformHeatTail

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

/-- A single choice of positive roots. All heat assertions concern the same expansion. -/
def ChamberFormula (R : ι → Factor V) [Fintype (group R)] (L : Submodule ℤ V)
    (q : V) (n : ι → ℕ) (D : Spectrum V τ) : Prop :=
  (∃ U : V → V → ℂ, PolynomialBasis R L q U ∧
    ∀ [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsProbabilityMeasure μ]
      {K : Set V} (b : Average L μ K), OperatorFormula R n q b U D) ∧
  (∀ t, D.layer t ≠ 0 ↔ (Level R L q t).Nonempty) ∧
  (Nontrivial V → ∃ u, MinimumWeight R L q u) ∧
  (∀ u, MinimumWeight R L q u →
    (∀ v ∈ Level R L q (rate (energy R u)), v = u ∨ v ∈ orbit R (-u)) →
    D.First (rate (energy R u)) ∧
    (¬ ∀ x, D.layer (rate (energy R u)) x = D.layer (rate (energy R u)) 0) ∧
    ∃ c b : ℝ, 0 < c ∧ ∀ x, D.layer (rate (energy R u)) x = c * (orbitSum R u x).re + b)

/-- The invariant spectrum and expansion for the prescribed heat profile. -/
def InvariantSpectrum (R : ι → Factor V) (L : Submodule ℤ V) (G : ℝ → V → ℝ) : Prop :=
  (∃ q, Oriented R q) ∧
  (∀ [MeasurableSpace V] [BorelSpace V], ∃ μ : Measure V, IsProbabilityMeasure μ ∧
    ∃ K, Average L μ K) ∧
  ∃ (_ : Fintype (group R)) (n : ι → ℕ) (τ : Type) (D : Spectrum V τ),
    Natural R n ∧
    (∀ t, 0 < t → D.profile t = G t) ∧
    (∀ t, 0 < t → ∀ x, HasSum (fun s => D.layer s x * exp (-s*t)) (G t x)) ∧
    (∀ x, D.layer 0 x = 1) ∧
    (∀ s, ComplexEigen R L s (fun x => (D.layer s x:ℂ))) ∧
    (∀ r ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ContDiff ℝ ∞ (G t - D.retained r t) ∧
      ∀ x, exp (r*t) * (|(G t - D.retained r t) x| +
        ‖fderiv ℝ (G t - D.retained r t) x‖) < ε) ∧
    ∀ q, Oriented R q → ChamberFormula R L q n D

end
end PolarHeat.Harmonic
