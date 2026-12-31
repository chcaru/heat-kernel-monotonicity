/-
Every classical kernel gives a separate fundamental solution at every pole.
-/
import PolarHeat.DeltaUniqueness
import PolarHeat.HeatIdentify

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
    {K F : ℝ → X → X → ℝ} {u : ℝ → X → ℝ} {s t : ℝ}

variable [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem HeatKernel.delta (k : HeatKernel E μ K) : FundamentalSolution E μ K := by
  refine ⟨k.volume,fun o => ?_⟩
  have h := k.trial o
  have e (s : ℝ) (hs : 0 < s) : K s o = fun x => K s x o := funext (k.balance _ hs o)
  refine ⟨h.continuous.congr (fun z hz => congrFun (e _ hz.1) _),?_,?_,
    fun f hf => k.initial hf.continuous o⟩
  · intro t ht
    rw [e t ht]
    exact h.twice t ht
  intro t ht x
  rw [e t ht]
  have hh := h.equation t ht x
  simp only [Pi.zero_apply,add_zero] at hh
  exact hh.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds ht] with r hr using congrFun (e r hr) x)

end
end PolarHeat.Riemann
