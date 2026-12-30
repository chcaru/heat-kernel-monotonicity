/-
Construct the global exponential, with minimizing segments and complete geodesics, from the defining symmetric manifold axioms.
-/
import PolarHeat.OrthogonalModel
import PolarHeat.RadialMinimization

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Representation

theorem Symmetric.model (g : Symmetric E X) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : FiniteDimensional ℝ H) (b : X → H), Full E b := by
  haveI := g.compact
  haveI := g.connected
  haveI := g.manifold
  haveI := g.distance
  haveI := g.tensor
  exact orthogonal_model E X

/-- A single smooth exponential at each pole, including every minimizing
segment on the entire closed interval and the exact radial distance test. -/
theorem Symmetric.exponential (g : Symmetric E X) :
    ∃ exp : (x : X) → TangentSpace 𝓘(ℝ,E) x → X,
      (∀ x, ContMDiff 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) ∞ (exp x)) ∧
      (∀ x, exp x 0 = x) ∧
      (∀ x v, mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (exp x) 0 v = v) ∧
      (∀ x v, Geodesic ‖v‖ (fun t => exp x (t • v))) ∧
      (∀ x v, Segment (fun t => exp x (t • v)) ↔ dist x (exp x v) = ‖v‖) ∧
      (∀ γ : ℝ → X, Segment γ → ∃ v, ‖v‖ = dist (γ 0) (γ 1) ∧
        ∀ t ∈ Set.Icc (0:ℝ) 1, γ t = exp (γ 0) (t • v)) ∧
      (∀ x y, ∃ v, exp x v = y ∧ ‖v‖ = dist x y) := by
  haveI := g.compact
  haveI := g.manifold
  haveI := g.distance
  haveI := g.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := g.model
  obtain ⟨R⟩ := g.reflections
  exact ⟨R.Exp h,R.Exp_smooth h,R.Exp_zero h,R.initial h,R.geodesic h,R.minimizes h,
    fun _ => R.straight h,R.shortest h⟩

end
end PolarHeat.Riemann
