/-
The derivative and cut tests depend only on the smooth metric, positive-time equation and unit-mass initial condition. The distances are infima of Riemannian path lengths.
-/
import PolarHeat.CompactHeatExistence

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

open Levi

theorem tests :
    letI := Manifold.metrizableSpace 𝓘(ℝ,E) X
    letI := TopologicalSpace.metrizableSpaceMetric X
    letI := borel X
    ∀ {C : Connection E X} {μ : Measure X} {K : ℝ → X → X → ℝ},
    IsLevi C → ProbabilityVolume E μ →
    (∀ o, PointHeat C μ o (fun t => K t o)) →
    (∀ {J : Type} [Fintype J] (c : J → ℝ) (p q : J → TestJet E X),
      let f := fun t => ∑ i, c i * (p i).mixed (q i) (K t)
      AnalyticOnNhd ℝ f (Set.Ioi 0) ∧
      (((∃ᶠ t in atTop, f t = 0) ∨ ∃ b : ℝ, 0 < b ∧ ∃ᶠ t in 𝓝[≠] b, f t = 0) →
        ∀ t, 0 < t → f t = 0) ∧
      ((¬ ∀ t, 0 < t → f t = 0) → (∀ᶠ t in atTop, f t < 0) ∨ ∀ᶠ t in atTop, 0 < f t)) ∧
    (∀ (a : X) (c : ℝ → X) (B : ℝ),
      MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0 →
      riemannianEDist 𝓘(ℝ,E) a (c 0) < ⊤ →
      HasDerivAt (fun u => (riemannianEDist 𝓘(ℝ,E) a (c u)).toReal^2/2) B 0 →
      Tendsto (fun t : ℝ => 2*t*deriv (fun u => Real.log (K t a (c u))) 0)
        (𝓝[>] 0) (𝓝 (-B))) ∧
    (∀ a b : X, (Part.paths E a b).Infinite →
      Tendsto (fun t : ℝ => t^((Module.finrank ℝ E:ℝ)/2) *
        Real.exp ((riemannianEDist 𝓘(ℝ,E) a b).toReal^2/(4*t)) * K t a b)
        (𝓝[>] 0) atTop) := by
  letI := Manifold.metrizableSpace 𝓘(ℝ,E) X
  letI := TopologicalSpace.metrizableSpaceMetric X
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  intro C μ K h v u
  have D : FundamentalSolution E μ K := ⟨v,fun o => h.point_heat.mp (u o)⟩
  exact ⟨fun c p q => all_rigidity D c p q,cuts D⟩

end Components
end
end PolarHeat.Riemann
