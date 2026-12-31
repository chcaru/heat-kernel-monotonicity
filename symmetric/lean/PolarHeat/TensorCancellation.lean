/-
Prescribe the cancelling row through its curvature eigenvalues and dimensions. The derivative of the second term gives the positive constant at the metric scale.
-/
import PolarHeat.PointMassCancellation
import PolarHeat.FaceOnTensor

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace TensorIsometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [FiniteDimensional ℝ E] (r : Symmetries E X)
include r

open PDE Real Module Levi Deck ClassicalType

open Stratum

theorem cancellation_order :
    letI := intrinsic E X
    letI := borel X
    SimplyConnectedSpace X →
    ∀ (x : X) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x) {ι : Type} [Fintype ι]
      {Q : ι → Factor V} {Λ : Submodule ℤ V} {P : V → X},
    CurvatureData E x A Q Λ → (∀ v, Endpoint E x (A v) (P v)) →
    ∀ (D : Connection E X) (μ : Measure X) (u : ℝ → X → ℝ),
    IsLevi D → ProbabilityVolume E μ → PointHeat D μ x u →
    let G := fun t y => u t (P y)
    ∀ {ρ : ℝ} {f : Fin 3 → V}, Chart ρ f → Rows Q (rescale ρ ∘ f) 2 0 1 →
    let x := point f 1 2
    let d := direction f 1 2
    (∀ y, ClassicalType.Star Q y → Riemann.correction Q G y =
      14*π^2/ρ + transportSum Q y) ∧
    Line Q x d ∧ ampSlope Q x d = 0 ∧ Stratum.shift Q x d = 0 ∧
    (∃ (c : ℝ) (b : ℝ → ℝ), 0 < c ∧
      Expansion (fun t s => scaledFace Q G x d t s / (c * amp Q (x+s • d))) (fun _ => 1) b ∧
      deriv b 0 = (405/4 - 27*√3/4*π - 6*π^2) / ρ ∧ 0 < deriv b 0) ∧
    Tendsto (fun t => (fderiv ℝ (G t) x d / G t x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 ((405/4 - 27*√3/4*π - 6*π^2) / ρ)) := by
  letI := intrinsic E X
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  have s := symmetric r
  intro hs x V _ _ A ι _ Q Λ P q j D μ u hc v g G ρ f hf hr
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) := inferInstanceAs (FiniteDimensional ℝ E)
  haveI : FiniteDimensional ℝ V := FiniteDimensional.of_injective A.toLinearMap A.injective
  exact s.axes_cancellation hc v g q j hs hf hr

end TensorIsometry

end
end PolarHeat.Riemann
