/-
Uniform convergence at zero and the semigroup law give joint continuity on the closed time strip.
-/
import PolarHeat.HeatUniformity

open MeasureTheory Filter Metric
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {C : ℝ} {f : X → ℝ} {K : ℝ → X → X → ℝ}

theorem Uniform.closed_strip (u : Uniform μ) (p : Kernel μ K) (d : Error μ K C)
    (hf : Continuous f) :
    UniformContinuousOn (fun z : ℝ × X => propagate μ K z.1 f z.2)
      (Set.Ici (0:ℝ) ×ˢ Set.univ) := by
  rw [uniformContinuousOn_iff]
  intro ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,hfδ⟩ := mem_nhdsWithin_iff.mp (u.initial p d hf he')
  obtain ⟨r,hr,hfr⟩ := u.slices p d hf he'
  have htime (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : dist s t < δ) (x : X) :
      |propagate μ K t f x - propagate μ K s f x| ≤ ε/3 := by
    wlog h : s ≤ t generalizing s t
    · rw [abs_sub_comm]
      exact this _ _ ht hs (by rwa [dist_comm]) (le_of_not_ge h)
    rcases h.eq_or_lt with rfl|h
    · simpa using he'.le
    have hh := hfδ (a := t-s) ⟨by simpa [mem_ball,Real.dist_eq,abs_sub_comm] using hst,
      sub_pos.mpr h⟩
    simpa using p.change hs (sub_pos.mpr h) hf hh x
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  rintro ⟨s,x⟩ hs ⟨t,y⟩ ht h
  rw [Prod.dist_eq,max_lt_iff] at h
  have h₁ := htime s t hs.1 ht.1 (h.1.trans_le (min_le_left _ _)) x
  have h₂ := hfr t ht.1 x y (h.2.trans_le (min_le_right _ _))
  rw [Real.dist_eq,abs_sub_comm]
  exact (abs_sub_le _ (propagate μ K t f x) _).trans_lt (by linarith)

end
end PolarHeat.Walk
