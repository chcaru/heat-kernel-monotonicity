/-
The full distant-contribution estimate in local coordinates, on every compact Riemannian manifold.
-/
import PolarHeat.PolynomialJetBound
import PolarHeat.IteratedDecay

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

namespace HeatKernel
open Real Stencil
include k

theorem chart_growth (p : X) :
    ∃ U ∈ 𝓝 (chartAt E p p), IsOpen U ∧ U ⊆ (chartAt E p).target ∧
    Growth U (fun t y => K t y ∘ (chartAt E p).symm) := by
  obtain ⟨G,F,Z,r,d,h⟩ := moving (E := E) p
  obtain ⟨χ,S,b⟩ := h.patch
  have ho := b.domain.inter (chartAt E p).open_target
  exact ⟨_,ho.mem_nhds ⟨b.center,(chartAt E p).map_source (mem_chart_source E p)⟩,
    ho,Set.inter_subset_right,fun _ ht y => (b.row_smooth k ht y).mono Set.inter_subset_left,
    fun m _ hP hs => b.polynomial k m hP (hs.trans Set.inter_subset_left)⟩

theorem chart_decay (p : X) :
    ∃ U ∈ 𝓝 (chartAt E p p), IsOpen U ∧ U ⊆ (chartAt E p).target ∧
      Growth U (fun t y => K t y ∘ (chartAt E p).symm) ∧
      ∀ m : ℕ, Decay U (fun y z => dist y ((chartAt E p).symm z)^2)
        (fun t y => iteratedFDeriv ℝ m (K t y ∘ (chartAt E p).symm)) := by
  obtain ⟨U,hU,ho,hs,hg⟩ := k.chart_growth p
  have hd : Decay U (fun y z => dist y ((chartAt E p).symm z)^2)
      (fun t y => K t y ∘ (chartAt E p).symm) := by
    intro P _ _ ε hε
    filter_upwards [k.global_upper ε hε] with t ht y z _
    rw [Function.comp_apply,Real.norm_eq_abs]
    exact ht _ _
  refine ⟨U,hU,ho,hs,hg,hd.iterate hg ho ?_⟩
  intro a ha
  apply ContinuousAt.continuousWithinAt
  exact ((continuousAt_fst.dist (((chartAt E p).symm.continuousAt (hs ha.2)).comp
    continuousAt_snd)).pow 2)

end HeatKernel
end
end PolarHeat.Riemann
