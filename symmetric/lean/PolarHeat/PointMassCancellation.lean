/-
The first correction at the cancelling B₃ face for every classical point-source solution in the prescribed frame.
-/
import PolarHeat.IntrinsicRadialSource
import PolarHeat.GeometricCancellation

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

open Deck Stratum ClassicalType

theorem Symmetric.axes_cancellation (hs : SimplyConnectedSpace X) {r : ℝ} {f : Fin 3 → V}
    (hf : Chart r f) (hr : Rows Q (rescale r ∘ f) 2 0 1) :
    let G := fun t y => u t (P y)
    let x := point f 1 2
    let d := direction f 1 2
    (∀ y, ClassicalType.Star Q y → Riemann.correction Q G y =
      14*π^2/r + transportSum Q y) ∧
    Line Q x d ∧ ampSlope Q x d = 0 ∧ Stratum.shift Q x d = 0 ∧
    (∃ (c : ℝ) (b : ℝ → ℝ), 0 < c ∧
      Expansion (fun t s => scaledFace Q G x d t s / (c * amp Q (x+s • d))) (fun _ => 1) b ∧
      deriv b 0 = (405/4 - 27*√3/4*π - 6*π^2) / r ∧ 0 < deriv b 0) ∧
    Tendsto (fun t => (fderiv ℝ (G t) x d / G t x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 ((405/4 - 27*√3/4*π - 6*π^2) / r)) := by
  obtain ⟨p,K,k,_,_,he⟩ := s.axes_source hc v g q j
  rw [← he]
  exact p.cancellation s k hs hf hr

end
end PolarHeat.Riemann
