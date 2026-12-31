/-
Identify each nonnegative continuous datum with a positive weak trajectory and its classical density.
-/
import PolarHeat.PointInitialData

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]
open Geometry Metric

namespace PointFlow
variable (P : PointFlow E X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (v : ProbabilityVolume E μ) {t : ℝ}

include v

theorem representation (f : C(X,ℝ)) (hf : ∀ x, 0 ≤ f x) :
    ∃ A, Evolution (generator E X) (functional μ f) A ∧
      ∀ t, 0 < t → P.read f t = field E μ A t := by
  haveI : Nonempty X := by
    obtain ⟨x,-⟩ := nonempty_of_measure_ne_zero (μ:=μ) (s:=Set.univ) (by simp)
    exact ⟨x⟩
  obtain ⟨A,ev⟩ := evolve E (functional μ f)
  have hl : Positive (functional μ f) := positive_law hf
  refine ⟨A,ev,fun t ht => funext fun x => ?_⟩
  have h := ev.dual v (P.good x) hl (positive_eval x) ht
  rw [apply_integral,(P.good x).pack_field v (positive_eval x) ht] at h
  change P.S x t f = _
  rw [(P.good x).density v (positive_eval x) ht]
  refine Eq.trans ?_ (h.trans (congrFun (ev.pack_field v hl ht) x))
  exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

theorem nonnegative (f : C(X,ℝ)) (hf : ∀ x, 0 ≤ f x) : Solution E (P.read f) := by
  obtain ⟨A,ev,h⟩ := P.representation v f hf
  have hl : Positive (functional μ f) := positive_law hf
  constructor
  · rintro ⟨s,x⟩ ⟨hs,-⟩
    rcases (show (0:ℝ) ≤ s from hs).eq_or_lt with rfl|hs'
    · exact P.initial f x
    have hc := (ev.trajectory v hl).continuousAt (isOpen_Ioi.mem_nhds hs')
    apply ContinuousAt.continuousWithinAt
    apply ((hc.comp continuousAt_fst).eval continuousAt_snd).congr
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hs')] with y hy
    exact (congrFun (ev.pack_field v hl hy) y.2).trans (congrFun (h y.1 hy).symm y.2)
  · intro s hs
    rw [h s hs]
    exact twice_smooth (ev.smooth_field v hl hs)
  intro s hs x
  rw [h s hs]
  apply (ev.equation v hl hs x).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with y hy using congrFun (h _ hy) x

end PointFlow

end
end PolarHeat.Riemann.Diffusion
