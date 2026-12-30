/-
Every central-quotient row produces both subgroup bounds, the cut test, finite exceptions and a fixed early rise.
-/
import PolarHeat.CentralCutRow
import PolarHeat.CutFinite
import PolarHeat.CutRise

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

theorem Restricted.central_cut {H : Submodule ℤ V} {Z B : ℝ} (hr : CutRow Q Λ H Z B) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    B < Z ∧ {t | Good K t}.Finite ∧ ∃ (z : V) (i : ι),
      let ξ := Deck.part Q z i
      let x := cutPoint z ξ
      let γ := fun u : ℝ => q.expo (q.J.axis (u • (x-z)))
      Outside Λ H z ∧ ‖z‖^2 = Z ∧ 2*‖ξ‖^2 = B ∧ touched Q z i ∧
      (∀ w ∈ H, 2*⟪z,w⟫ ≤ ‖w‖^2 ∧ 2*⟪ξ,w⟫ ≤ ‖w‖^2) ∧
      (∀ t, Good K t → fderiv ℝ (G t) x (z-ξ) = 0) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), fderiv ℝ (G t) x (z-ξ) < 0) ∧
      Tendsto (fun t => 2*t * fderiv ℝ (log ∘ G t) x (z-ξ))
        (𝓝[>] (0:ℝ)) (𝓝 (-(ratio z ξ * ‖z-ξ‖^2))) ∧
      Geodesic ‖x-z‖ γ ∧ Segment γ ∧ 0 < dist (γ 0) (γ 1) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun u => K t (γ 0) (γ u)) d 1 := by
  obtain ⟨hq,hb,z,i,hz,hi,hu,hv⟩ := hr
  have hl : 2 * ‖Deck.part Q z i‖^2 < ‖z‖^2 := by rwa [hu,hv]
  obtain ⟨_,_,_,hc,_⟩ := q.presentation s
  have h := (periods_compact hc.central).cut hz hq hi hl
  refine ⟨hb,q.cut_finite s k hz hq hi hl,z,i,hz,hu,hv,hi,
    fun _ hw => ⟨hz.bound hw,hz.half_bound h.twice h.orth hw⟩,?_,
    q.cut_negative s k hz hq hi hl,q.cut_rate s k hz hq hi hl,q.cut_rise s k hz hq hi hl⟩
  exact fun t ht => (q.cut_slopes s k hz hq hi hl ht.1).2.2.2 ht
end
end PolarHeat.Riemann
