/-
Similarity of the heat kernels with probability normalization. The factors cancel at each finite step.
-/
import PolarHeat.RescaledAverages

open Filter MeasureTheory Real
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {e : X ≃ₜ Y} {c s t : ℝ}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y}

variable {K : ℝ → X → X → ℝ} {F : ℝ → Y → Y → ℝ}

lemma Rescales.limit (h : Rescales e c) (k : Limit (μ.map e) F) :
    Limit μ (fun t x y => F (c^2*t) (e x) (e y)) := by
  intro t ht x y
  have hc := pow_pos h.pos 2
  obtain ⟨a,ha,hb⟩ := k _ (mul_pos hc ht) (e x) (e y)
  refine ⟨fun s => a (c^2*s),ha.comp ?_,fun s hs => ?_⟩
  · apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa [ContinuousWithinAt] using! (continuous_const.mul continuous_id :
      Continuous (fun x : ℝ => c^2*x)).continuousWithinAt (x := 0) (s := Set.Ioi 0),
      eventually_mem_nhdsWithin.mono fun _ hx => mul_pos hc hx⟩
  rw [← h.probe_eq]
  exact hb _ (mul_pos hc hs)

theorem Rescales.heat_eq [CompactSpace Y] (h : Rescales e c) (k : Heat K) (f : Heat F)
    (ht : 0 < t) (x y : X) : K t x y = F (c^2*t) (e x) (e y) := by
  obtain ⟨-,μ,hμ,oμ,u,hk⟩ := k
  obtain ⟨-,ν,hν,oν,v,hf⟩ := f
  haveI := Measure.isProbabilityMeasure_map (μ := μ) e.measurable.aemeasurable
  haveI : (μ.map e).IsOpenPosMeasure := by
    constructor
    intro s ho hs
    rw [Measure.map_apply e.measurable ho.measurableSet]
    exact ((ho.preimage e.continuous).measure_pos μ (hs.preimage e.surjective)).ne'
  rw [← (h.uniform u).unique v] at hf
  exact congrFun (congrFun (hk.unique (h.limit hf) ht) x) y

end
end PolarHeat.Walk
