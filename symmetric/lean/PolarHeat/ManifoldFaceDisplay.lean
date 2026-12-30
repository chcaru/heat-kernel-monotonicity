/-
Full differentiated Lemma 11.1 for every simply connected space and every bounded tangential line.
-/
import PolarHeat.FaceDisplay
import PolarHeat.StratumConditions
import PolarHeat.IntrinsicCorootIff
import PolarHeat.PhysicalPulse
import PolarHeat.RestrictedCorrection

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
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

open Deck
variable {z v : V}
include q

open Real Geometry Module

open Stratum

theorem Restricted.face_expansion (hs : SimplyConnectedSpace X) (a d : V)
    (h : ∀ i, |⟪(Q i).a,a⟫| ≤ 1)
    (ht : ∀ i, ⟪(Q i).a,a⟫ = 0 ∨ |⟪(Q i).a,a⟫| = 1 → ⟪(Q i).a,d⟫ = 0) :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
    let M₁ := ∑ i ∈ walls Q a, (Q i).m
    ∃ (c C δ τ : ℝ) (b : ℝ → ℝ) (H : ℝ → ℝ → ℝ), 0 < c ∧ 0 < C ∧ 0 < δ ∧ 0 < τ ∧
      (∀ s : ℝ, |s| < δ → ContDiffAt ℝ ∞ b s ∧ ∀ t ∈ Set.Ioo (0:ℝ) τ,
        G t (a+s • d) = c * t^(-((finrank ℝ E : ℝ) + M₁)/2) * exp (-‖a+s • d‖^2/(4*t)) *
          faceAmp Q a (a+s • d) * (1 + t*b s + H t s) ∧
        ContDiffAt ℝ 1 (H t) s ∧ |H t s| ≤ C*t^2 ∧ |deriv (H t) s| ≤ C*t^2) ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), DifferentiableAt ℝ (fun s : ℝ => correction Q G
        ((1-ε) • (a+s • d))) 0) ∧
      Tendsto (fun ε : ℝ => deriv (fun s : ℝ => correction Q G ((1-ε) • (a+s • d))) 0)
        (𝓝[>] 0) (𝓝 (deriv b 0 + ∑ i ∈ walls Q a, (Q i).m * ⟪(Q i).a,a⟫ * mixedLog Q a d (Q i).a)) := by
  intro G M₁
  have he : -(Stratum.order Q a) = -((finrank ℝ E : ℝ) + M₁)/2 := by
    rw [Stratum.order,q.half_dimension]
    dsimp [M₁]
    ring
  rw [← he]
  exact Stratum.display (q.star_flow s k ((q.simply_iff s).mp hs)) (line_iff.mpr ⟨h,ht⟩)
end
end PolarHeat.Riemann
