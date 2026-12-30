/-
The common tangential derivative is strictly negative at every sufficiently small time.
-/
import PolarHeat.ManifoldCutRate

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

theorem Restricted.cut_negative (hz : Outside Λ H z) (hq : compactPeriods Q Λ ≤ H)
    (hi : touched Q z i) (hl : 2 * ‖Deck.part Q z i‖^2 < ‖z‖^2) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    let ξ := Deck.part Q z i
    let x := cutPoint z ξ
    ∀ᶠ t in 𝓝[>] (0:ℝ), fderiv ℝ (G t) x (z-ξ) < 0 := by
  obtain ⟨g,_,_,hc,_⟩ := q.presentation s
  have h := (periods_compact hc.central).cut hz hq hi hl
  have hr := q.cut_rate s k hz hq hi hl
  intro G ξ x
  filter_upwards [hr.eventually (gt_mem_nhds (neg_neg_of_pos h.positive)),
    self_mem_nhdsWithin] with t hd ht
  have h₀ : 0 < t := ht
  have hg : ContDiff ℝ 2 (G t) := (q.flat_facts s k _ h₀).1
  have hp : 0 < G t x := (q.flat_facts s k _ h₀).2.2 x
  change 2*t * fderiv ℝ (log ∘ G t) x (z-ξ) < 0 at hd
  rw [Spatial.log_gradient hg.contDiffAt hp] at hd
  by_contra! hh
  exact hd.not_ge (mul_nonneg (by positivity) (div_nonneg hh hp.le))
end
end PolarHeat.Riemann
