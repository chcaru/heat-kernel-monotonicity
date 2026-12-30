/-
Intrinsic statements for polar restriction of functions, volume, Laplacians and eigenfunctions.
-/
import PolarHeat.ConnectedTransvections
import PolarHeat.RadialOrthogonality
import PolarHeat.ManifoldList
import PolarHeat.IntrinsicVolume
import PolarHeat.IntrinsicLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Harmonic
variable {σ : X → X ≃ᵢ X} {x : X} {φ : V → X}

/-- The range of restriction on continuous functions. -/
structure FlatFunction (Q : ι → Factor V) (Λ : Submodule ℤ V) (p : V → ℝ) : Prop where
  cont : Continuous p
  periodic : Periodic Λ p
  weyl : ∀ g : Harmonic.group Q, ∀ v, p (g.val v) = p v

variable (E) in
/-- Polar restriction at the specified pole, with the genuine transvection
stabilizer, Riemannian probability volume and classical Laplacian. -/
structure PolarRestriction (σ : X → X ≃ᵢ X) (x : X)
    (Q : ι → Factor V) (Λ : Submodule ℤ V) (φ : V → X) : Prop where
  restrict : ∀ u : X → ℝ, Continuous u → PoleInvariant σ x u → FlatFunction Q Λ (u ∘ φ)
  extend : ∀ p : V → ℝ, FlatFunction Q Λ p →
    ∃! u : X → ℝ, Continuous u ∧ PoleInvariant σ x u ∧ u ∘ φ = p
  smooth : ∀ u : X → ℝ, Continuous u → PoleInvariant σ x u →
    (ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ↔ ContDiff ℝ ∞ (u ∘ φ))
  operator : ∀ u : X → ℝ, Twice E u → PoleInvariant σ x u →
    ContDiff ℝ 2 (u ∘ φ) ∧ ∀ v, Free Q v → laplacian E u (φ v) = radialOp Q (u ∘ φ) v
  eigen : ∀ (t : ℝ) (p : V → ℝ), RadialEigen Q Λ t p →
    ∃! u : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ∧ PoleInvariant σ x u ∧
      (∀ y, -laplacian E u y = t * u y) ∧ u ∘ φ = p
  volume : ∀ [MeasurableSpace X] [BorelSpace X] (μ : Measure X), ProbabilityVolume E μ →
    ∀ [MeasurableSpace V] [BorelSpace V] (ν : Measure V) [IsProbabilityMeasure ν]
      (B : Set V), Average Λ ν B → ∀ (n : ι → ℕ), Natural Q n →
      0 < (∫ v, jac Q n v ∂ν) ∧ ∀ u : X → ℝ, Continuous u → PoleInvariant σ x u →
        (∫ v, jac Q n v * u (φ v) ∂ν) = (∫ v, jac Q n v ∂ν) * ∫ y, u y ∂μ
end
end PolarHeat.Riemann
