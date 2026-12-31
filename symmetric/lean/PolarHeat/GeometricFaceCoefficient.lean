/-
The full differentiated expansion in the given geodesic coordinates. The source is a single point mass and the roots are read from the covariant curvature.
-/
import PolarHeat.IntrinsicRadialSource
import PolarHeat.PositiveFaceExpansion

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

theorem Symmetric.axes_face (hs : SimplyConnectedSpace X) {a d : V} {γ : ι → V}
    (ho : ∀ i, γ i = (Q i).a ∨ γ i = -(Q i).a) (h : ∀ i, ⟪γ i,a⟫ ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ i, ⟪γ i,a⟫ = 0 ∨ ⟪γ i,a⟫ = 1 → ⟪γ i,d⟫ = 0) :
    let G := fun t y => u t (P y)
    let S₁ := Finset.univ.filter (fun i => ⟪γ i,a⟫ = 1)
    let M₁ := ∑ i ∈ S₁, (Q i).m
    let g := fun x => log (Stratum.Chamber.F Q γ a x)
    ∃ (c C δ τ ℓ : ℝ) (b : ℝ → ℝ) (H : ℝ → ℝ → ℝ), 0 < c ∧ 0 < C ∧ 0 < δ ∧ 0 < τ ∧
      (∀ u : ℝ, |u| < δ → ContDiffAt ℝ ∞ b u ∧ ∀ t ∈ Set.Ioo (0:ℝ) τ,
        G t (a+u • d) = c * t^(-((finrank ℝ E : ℝ) + M₁)/2) * exp (-‖a+u • d‖^2/(4*t)) *
          Stratum.Chamber.A Q γ a (a+u • d) * (1 + t*b u + H t u) ∧
        ContDiffAt ℝ 1 (H t) u ∧ |H t u| ≤ C*t^2 ∧ |deriv (H t) u| ≤ C*t^2) ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), DifferentiableAt ℝ (fun u : ℝ => correction Q G
        ((1-ε) • (a+u • d))) 0) ∧
      Tendsto (fun ε : ℝ => deriv (fun u : ℝ => correction Q G ((1-ε) • (a+u • d))) 0)
        (𝓝[>] 0) (𝓝 ℓ) ∧
      deriv b 0 = ℓ - ∑ i ∈ S₁, (Q i).m * fderiv ℝ (fderiv ℝ g) a (γ i) d := by
  obtain ⟨p,K,k,_,_,he⟩ := s.axes_source hc v g q j
  rw [← he]
  exact p.positive_expansion s k hs ho h ht

end
end PolarHeat.Riemann
