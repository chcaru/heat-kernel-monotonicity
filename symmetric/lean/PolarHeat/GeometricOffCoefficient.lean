/-
The off-cut expansion including its first coefficient and uniform second spatial derivatives, stated for the ordinary Riemannian exponential.
-/
import PolarHeat.IntrinsicRadialSource
import PolarHeat.ManifoldOffCoefficient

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
    {x : X} {A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x} {P : V → X}
    (s : Symmetric E X)
open Real Geometry Module Levi

variable [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {u : ℝ → X → ℝ}
    {D : Connection E X} (hc : IsLevi D) (v : ProbabilityVolume E μ) (g : PointHeat D μ x u)
    (q : CurvatureData E x A Q Λ) (j : ∀ v, Endpoint E x (A v) (P v))

include s hc v g q j

open Deck ClassicalType

theorem Symmetric.axes_off :
    let G := fun t y => u t (P y)
    ∃ c : ℝ, 0 < c ∧
    Tendsto (fun t => t^((finrank ℝ E : ℝ)/2) * u t x)
      (𝓝[>] (0:ℝ)) (𝓝 c) ∧
    ∀ S : Set V, IsCompact S → (∀ y ∈ S, InCell Λ y ∧ Single Λ y) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ S,
      G t y = c * t ^ (-(finrank ℝ E : ℝ)/2) * exp (-‖y‖^2 / (4*t)) * amp Q y *
        (1 + t * correction Q G y + offError Q G t y) ∧
      ContDiffAt ℝ ∞ (correction Q G) y ∧ ContDiffAt ℝ 2 (offError Q G t) y ∧
      |offError Q G t y| + ‖fderiv ℝ (offError Q G t) y‖ +
        ‖fderiv ℝ (fderiv ℝ (offError Q G t)) y‖ ≤ C * t^2 := by
  obtain ⟨p,K,k,hp,hu,he⟩ := s.axes_source hc v g q j
  have a := p.off_coefficient s k
  rw [← he,← hu,← hp]
  exact a

end
end PolarHeat.Riemann
