/-
Both radial derivatives at the cut and the pointwise vanishing rule at a good time.
-/
import PolarHeat.ManifoldCutRate
import PolarHeat.CutPolarNormal
import PolarHeat.MetricRise
import PolarHeat.PaperQuantifiers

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

variable {H : Submodule ℤ V} {i j : ι} {ξ : V}

theorem Restricted.cut_slopes (hz : Outside Λ H z) (hq : compactPeriods Q Λ ≤ H)
    (hi : touched Q z i) (hl : 2 * ‖Deck.part Q z i‖^2 < ‖z‖^2) {t : ℝ} (ht : 0 < t) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    let ξ := Deck.part Q z i
    let x := cutPoint z ξ
    let A := fderiv ℝ (G t) x (z-ξ)
    fderiv ℝ (G t) x ξ = 0 ∧
      HasDerivAt (fun u : ℝ => G t (u • x)) (ratio z ξ * A) 1 ∧
      HasDerivAt (fun u : ℝ => G t (u • (x-z))) (-(1-ratio z ξ) * A) 1 ∧
      (Good K t → A = 0) := by
  haveI := s.compact
  obtain ⟨g,ha,he,hc,_,hp⟩ := q.presentation s
  haveI := k.volume.1
  obtain ⟨p⟩ := (hp k).spectral
  have h := p.spectrum g.D
  have hi' := periods_compact hc.central
  have hv := hi'.cut hz hq hi hl
  have hh := (h.regular.1.smooth _ ht).differentiable one_ne_zero (cutPoint z (Deck.part Q z i))
  have hu := h.regular.1.periodic _ ht
  have hn := Coupled.normal hi' (hp k).polar hz.mem ht i
  have h₁ := hu.endpoint hh Λ.zero_mem
  rw [sub_zero] at h₁
  have h₂ := hu.endpoint hh hz.mem
  have heq : onFlat g.T K = fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w)) := by
    funext t w
    rw [onFlat,ha,he]
    rfl
  rw [← heq]
  dsimp only
  refine ⟨hn,?_,?_,fun ht' => ?_⟩
  · convert h₁ using 1
    conv_rhs => arg 2; rw [Cutting.point_line]
    rw [map_add,map_smul,smul_eq_mul,hn,zero_add]
  · convert h₂ using 1
    conv_rhs => arg 2; rw [Cutting.back_line]
    rw [map_smul,smul_eq_mul]
  have hi₀ : t ∈ good Λ (onFlat g.T K) := by rw [← h.times]; exact ht'
  exact hv.forced hi₀.2 hu hh.hasFDerivAt
end
end PolarHeat.Riemann
