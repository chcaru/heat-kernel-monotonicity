/-
One fixed complete geodesic witnesses the coupling at all sufficiently small positive times.
-/
import PolarHeat.CutSign
import PolarHeat.ManifoldCutSlopes
import PolarHeat.RestrictedSegments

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

theorem Restricted.cut_rise (hz : Outside Λ H z) (hq : compactPeriods Q Λ ≤ H)
    (hi : touched Q z i) (hl : 2 * ‖Deck.part Q z i‖^2 < ‖z‖^2) :
    let ξ := Deck.part Q z i
    let x := cutPoint z ξ
    let γ := fun u : ℝ => q.expo (q.J.axis (u • (x-z)))
    Geodesic ‖x-z‖ γ ∧ Segment γ ∧ 0 < dist (γ 0) (γ 1) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun u => K t (γ 0) (γ u)) d 1 := by
  obtain ⟨g,_,_,hc,_⟩ := q.presentation s
  have h := (periods_compact hc.central).cut hz hq hi hl
  intro ξ x γ
  have he : Geodesic ‖x-z‖ γ := by
    simpa only [γ,map_smul,LinearIsometry.norm_map] using q.rays (q.J.axis (x-z))
  have hm := (q.minimizes s (x-z)).mpr h.near_z.translate
  refine ⟨he,hm,?_,?_⟩
  · rw [he.speed hm]
    have hw : z - ξ ≠ 0 := fun e => by
      have hn : 0 < ‖z-ξ‖^2 := h.pos_diff
      simp [e] at hn
    rw [show x-z = _ from Cutting.back_line z ξ,norm_smul]
    exact mul_pos (norm_pos_iff.mpr (neg_ne_zero.mpr h.left.ne')) (norm_pos_iff.mpr hw)
  filter_upwards [q.cut_negative s k hz hq hi hl,self_mem_nhdsWithin] with t hd ht
  obtain ⟨_,_,hr,_⟩ := q.cut_slopes s k hz hq hi hl ht
  have hp := mul_pos_of_neg_of_neg (neg_neg_of_pos h.left) hd
  exact ⟨_,hp,by simpa only [γ,zero_smul,map_zero] using hr⟩
end
end PolarHeat.Riemann
