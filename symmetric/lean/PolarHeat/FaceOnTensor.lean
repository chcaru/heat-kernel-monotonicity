/-
Lemma 11.1 stated directly on a smooth metric tensor with point symmetries. Construct the coordinates and prove both estimates for every permitted choice of roots, flat, source and line.
-/
import PolarHeat.GeometricOffCoefficient
import PolarHeat.GeometricFaceCoefficient
import PolarHeat.MetricFromTensor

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

theorem face_order :
    letI := intrinsic E X
    letI := borel X
    (∀ (x : X) (z : TangentSpace 𝓘(ℝ,E) x),
      ∃ F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x), z ∈ F ∧ FlatAxes E x F.subtypeₗᵢ) ∧
    (∀ (x : X) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x),
      (∃! P : V → X, ∀ v, Endpoint E x (A v) (P v)) ∧
      (FlatAxes E x A → ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Factor V) (Λ : Submodule ℤ V),
        CurvatureData E x A Q Λ)) ∧
    ∀ (x : X) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x) {ι : Type} [Fintype ι]
      {Q : ι → Factor V} {Λ : Submodule ℤ V} {P : V → X},
    CurvatureData E x A Q Λ → (∀ v, Endpoint E x (A v) (P v)) →
    ∀ (D : Connection E X) (μ : Measure X) (u : ℝ → X → ℝ),
    IsLevi D → ProbabilityVolume E μ → PointHeat D μ x u →
    let G := fun t y => u t (P y)
    (∃ c : ℝ, 0 < c ∧
    Tendsto (fun t => t^((finrank ℝ E : ℝ)/2) * u t x)
      (𝓝[>] (0:ℝ)) (𝓝 c) ∧
    ∀ S : Set V, IsCompact S → (∀ y ∈ S, InCell Λ y ∧ Single Λ y) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ S,
      G t y = c * t ^ (-(finrank ℝ E : ℝ)/2) * exp (-‖y‖^2 / (4*t)) * amp Q y *
        (1 + t * correction Q G y + offError Q G t y) ∧
      ContDiffAt ℝ ∞ (correction Q G) y ∧ ContDiffAt ℝ 2 (offError Q G t) y ∧
      |offError Q G t y| + ‖fderiv ℝ (offError Q G t) y‖ +
        ‖fderiv ℝ (fderiv ℝ (offError Q G t)) y‖ ≤ C * t^2) ∧
    (SimplyConnectedSpace X → ∀ (a d : V) (γ : ι → V),
    (∀ i, γ i = (Q i).a ∨ γ i = -(Q i).a) → (∀ i, ⟪γ i,a⟫ ∈ Set.Icc (0:ℝ) 1) →
    (∀ i, ⟪γ i,a⟫ = 0 ∨ ⟪γ i,a⟫ = 1 → ⟪γ i,d⟫ = 0) →
    let S₁ := Finset.univ.filter (fun i => ⟪γ i,a⟫ = 1)
    let M₁ := ∑ i ∈ S₁, (Q i).m
    let g := fun z => log (∏ i ∈ univ.filter (fun i => ⟪γ i,a⟫ ≠ 0),
        ⟪γ i,z⟫ ^ ((Q i).m/2))
    let A₀ := fun z => ∏ i ∈ univ.filter (fun i => 0 < ⟪γ i,a⟫ ∧ ⟪γ i,a⟫ < 1),
      (π * ⟪γ i,z⟫ / sin (π * ⟪γ i,z⟫)) ^ ((Q i).m/2)
    ∃ (c C δ τ ℓ : ℝ) (b : ℝ → ℝ) (H : ℝ → ℝ → ℝ), 0 < c ∧ 0 < C ∧ 0 < δ ∧ 0 < τ ∧
      (∀ u : ℝ, |u| < δ → ContDiffAt ℝ ∞ b u ∧ ∀ t ∈ Set.Ioo (0:ℝ) τ,
        G t (a+u • d) = c * t^(-((finrank ℝ E : ℝ) + M₁)/2) * exp (-‖a+u • d‖^2/(4*t)) *
          A₀ (a+u • d) * (1 + t*b u + H t u) ∧
        ContDiffAt ℝ 1 (H t) u ∧ |H t u| ≤ C*t^2 ∧ |deriv (H t) u| ≤ C*t^2) ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), DifferentiableAt ℝ (fun u : ℝ => correction Q G
        ((1-ε) • (a+u • d))) 0) ∧
      Tendsto (fun ε : ℝ => deriv (fun u : ℝ => correction Q G ((1-ε) • (a+u • d))) 0)
        (𝓝[>] 0) (𝓝 ℓ) ∧
      deriv b 0 = ℓ - ∑ i ∈ S₁, (Q i).m * fderiv ℝ (fderiv ℝ g) a (γ i) d) := by
  letI := intrinsic E X
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  have s := symmetric r
  refine ⟨s.through_axes,fun x V _ _ A => ⟨s.axis_endpoint A,s.on_axes⟩,?_⟩
  intro x V _ _ A ι _ Q Λ P q j D μ u hc v g
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) := inferInstanceAs (FiniteDimensional ℝ E)
  haveI : FiniteDimensional ℝ V := FiniteDimensional.of_injective A.toLinearMap A.injective
  exact ⟨s.axes_off hc v g q j,fun hs _ _ _ ho h ht => s.axes_face hc v g q j hs ho h ht⟩

end TensorIsometry

end
end PolarHeat.Riemann
