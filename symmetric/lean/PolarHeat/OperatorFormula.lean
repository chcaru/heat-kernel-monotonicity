/-
Collect the weighted spectrum and the kernel coefficients at every positive time.
-/
import PolarHeat.PolarOperator
import PolarHeat.OrthogonalCoefficient
import PolarHeat.RootCosets
import PolarHeat.PolarPolynomialBasis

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

open scoped InnerProductSpace
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsProbabilityMeasure μ]
    {K : Set V}

/-- The full closed operator and the heat coefficients in the weighted Hilbert space.
The averaging measure only chooses how to integrate periodic functions. -/
structure OperatorFormula (R : ι → Factor V) (n : ι → ℕ) (q : V)
    (b : Average L μ K) (U : V → V → ℂ) (D : Spectrum V τ) : Prop where
  mass : 0 < ∫ x, jac R n x ∂μ
  unique : ∀ X Y Z, (X,Y) ∈ b.operatorGraph R n → (X,Z) ∈ b.operatorGraph R n → Y = Z
  selfadjoint : ∀ X ∈ b.hilbert R n, ∀ Y ∈ b.hilbert R n,
    (X,Y) ∈ b.operatorGraph R n ↔
      ∀ U W, (U,W) ∈ b.operatorGraph R n → ⟪W,X⟫_ℂ = ⟪U,Y⟫_ℂ
  spectrum : ∀ z : ℂ, ¬ RegularPoint (b.hilbert R n) (b.operatorGraph R n) z ↔
    ∃ v ∈ Weights R L q, (rate (‖v‖^2 + ⟪rho R q,v⟫) : ℂ) = z
  multiplicities : ∀ t : ℝ,
    {X | (X,(t:ℂ) • X) ∈ b.operatorGraph R n} = (b.band R n t : Set (Lp ℂ 2 μ)) ∧
    FiniteDimensional ℂ (b.band R n t) ∧ finrank ℂ (b.band R n t) = (Level R L q t).ncard
  dense : (⨆ t, b.band R n t).topologicalClosure = b.hilbert R n
  distinct : ∀ u ∈ Weights R L q, ∀ v ∈ Weights R L q, u-v ∉ rootLattice R →
    pair μ R n (U u) (star (U v)) = 0
  coefficient : ∀ s F, ComplexEigen R L s F → ∀ t, 0 < t →
    polarCoefficient μ R n (fun x => (D.profile t x:ℂ)) F =
      star (F 0) / polarNormSq μ R n F * exp (-s*t)
  equal : ∀ u ∈ Weights R L q, ∀ v ∈ Weights R L q, v ∈ orbit R (-u) → ∀ t, 0 < t →
    polarCoefficient μ R n (fun x => (D.profile t x:ℂ)) (U v) =
    polarCoefficient μ R n (fun x => (D.profile t x:ℂ)) (U u)

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem Average.formula (b : Average L μ K) (d : Law L R D) (f : Oriented R q)
    (hn : Natural R n) (hd : ∀ x, D.layer 0 x = 1) (P : Family R L q) :
    OperatorFormula R n q b P.poly D := by
  obtain ⟨hu,hs,he,hm,ht⟩ := b.operator_theorem d.form f hn
  refine ⟨b.jacobian_mass d.form n,hu,hs,he,hm,ht,?_,?_,?_⟩
  · exact fun _ a _ c h => b.distinct_cosets d.form f P a c h n
  · exact fun _ _ hf _ => b.heat_coefficient d hn hd hf
  intro u a v c h t h₀
  rw [← P.conjugate d.form f hn a c h]
  exact b.equal_conjugate_coefficients d hn (eigenspace_mem.mp (P.member d.form a))
    (P.spec _ a).monic_positive.2 h₀

end
end PolarHeat.Harmonic
