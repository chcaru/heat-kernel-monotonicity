/-
The global diagonal gap and the normally convergent entire expansion on every metric geodesic.
-/
import PolarHeat.GeodesicIsometries
import PolarHeat.KillingSpectrum

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Symmetric E X) (k : HeatKernel E μ K)
include s k

open Modes

set_option maxHeartbeats 450000 in
theorem Symmetric.entire :
    letI := s.manifold
    ∃ D : Decomposition E μ,
      (∀ (r : ℝ) (f : C(X,ℝ)), f ∈ Modes.space E X r ↔
        Twice E f ∧ ∀ x, -laplacian E f x = r * f x) ∧
      (∀ (x y : X), x ≠ y → ∀ t, 0 < t →
        HasSum (fun i : Rate E X => (1/2:ℝ) * ‖D.evaluation i x - D.evaluation i y‖^2 *
          Real.exp (-i.1*t)) (K t x x - K t x y) ∧ K t x y < K t x x) ∧
      ∀ (d : ℝ) (γ : ℝ → X), Geodesic d γ → ∃ U : ℝ → X ≃ᵢ X,
        (∀ x, U 0 x = x) ∧ (∀ a b x, U (a+b) x = U a (U b x)) ∧
        (∀ x u, dist x (U u x) ≤ |u| * d) ∧
        (∀ u, U u (γ 0) = γ u) ∧
        (∀ i : Rate E X, ∃ G : D.Fiber i →L[ℂ] D.Fiber i, ‖G‖ ≤ d * Real.sqrt i.1 ∧
          ∀ a x, HasDerivAt (fun u => component (D.evaluation i) a (U u x))
            (component (D.evaluation i) (G a) x) 0) ∧
        ∀ t, 0 < t → D.Entire K U d (γ 0) t := by
  letI := s.manifold
  haveI := s.compact
  haveI := s.distance
  haveI := s.tensor
  haveI := k.volume.1
  haveI := s.openPos k.volume
  obtain ⟨D⟩ := Modes.decompose s k.volume
  refine ⟨D,fun _ _ => D.full_space k.volume,
    fun _ _ hn _ ht => D.diagonal_gap s k ht hn,fun d γ hg => ?_⟩
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨hd,U,hu,ha,hv,he⟩ := R.homogeneous_ray h hg
  exact ⟨U,hu,ha,hv,he,D.action_bound s U hu ha hd hv,
    fun _ ht => D.flow_entire s k U hu ha hd hv _ ht⟩
end
end PolarHeat.Riemann
