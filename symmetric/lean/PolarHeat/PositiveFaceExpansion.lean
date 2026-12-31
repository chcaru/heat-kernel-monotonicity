/-
Lemma 11.1 in positive-root coordinates, with the logarithmic Hessian and the contracted limit separated.
-/
import PolarHeat.OrientedHessianSum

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

open Stratum.Chamber

variable {γ : ι → V} {a d : V}

theorem Restricted.positive_expansion (hs : SimplyConnectedSpace X)
    (ho : ∀ i, γ i = (Q i).a ∨ γ i = -(Q i).a) (h : ∀ i, ⟪γ i,a⟫ ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ i, ⟪γ i,a⟫ = 0 ∨ ⟪γ i,a⟫ = 1 → ⟪γ i,d⟫ = 0) :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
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
  intro G S₁ M₁ g
  have hc : AtFace Q γ a := ⟨ho,h⟩
  obtain ⟨hb,hd⟩ := line_iff.mp (hc.line ht)
  obtain ⟨c,C,δ,τ,b,H,hc',hC,hδ,hτ,hx,he,hl⟩ := q.face_expansion s k hs a d hb hd
  obtain ⟨e,he',hp⟩ := Metric.mem_nhds_iff.mp ((Stratum.translated a d).eventually hc.amplitude)
  rw [← mixed_shift] at hl
  refine ⟨c,C,min e δ,τ,_,b,H,hc',hC,lt_min he' hδ,hτ,?_,he,hl,?_⟩
  · intro u hu
    have hv := hp (show u ∈ Metric.ball (0:ℝ) e by simpa using (lt_min_iff.mp hu).1)
    change faceAmp Q a (a+u • d) = _ at hv
    have hw := hx u (lt_min_iff.mp hu).2
    rw [hc.one,hv] at hw
    exact hw
  rw [hc.hessian_sum]
  exact (add_sub_cancel_right ..).symm

end
end PolarHeat.Riemann
