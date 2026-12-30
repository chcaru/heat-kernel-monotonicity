/-
Joint continuity and twice differentiability of compactly supported transplants.
-/
import PolarHeat.MetricWindow
import PolarHeat.SubmersionOpen

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

variable {g : T → Form T} {U : Set T} {χ : T → ℝ}
    {f : ℝ → T → ℝ} {n : ℕ} {t : ℝ}

namespace Window

variable (w : Window E φ g U)
include w

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem at_parameter (ha : a ∈ U) (hf : ContinuousAt (Function.uncurry f) (t,a)) :
    ContinuousAt (Function.uncurry (push φ U f)) (t,φ a) := by
  have hh := open_of_surjective (w.smooth a) ((w.regular ha).onto w.smooth)
  have he : map (fun z : ℝ × T => (z.1,φ z.2)) (𝓝 (t,a)) = 𝓝 (t,φ a) := by
    rw [nhds_prod_eq,nhds_prod_eq,← hh]
    simpa only [map_id] using! (Filter.prod_map_map_eq (m₁ := @id ℝ) (m₂ := φ)
      (f₁ := 𝓝 t) (f₂ := 𝓝 a)).symm
  rw [ContinuousAt,Function.uncurry,w.value ha,← he,tendsto_map'_iff]
  apply hf.tendsto.congr'
  filter_upwards [continuousAt_snd.eventually (w.domain.mem_nhds ha)] with z hz
  exact (w.value hz f z.1).symm

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem continuous (c : Truncation χ) (hs : tsupport χ ⊆ U)
    (hf : ∀ t y, y ∉ tsupport χ → f t y = 0)
    (hc : ∀ t, 0 < t → ∀ y, ContinuousAt (Function.uncurry f) (t,y)) :
    ContinuousOn (Function.uncurry (push φ U f)) (Set.Ioi (0:ℝ) ×ˢ Set.univ) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  by_cases hx : x ∈ φ '' U
  · obtain ⟨y,hy,rfl⟩ := hx
    exact (w.at_parameter hy (hc t ht y)).continuousWithinAt
  apply ContinuousAt.continuousWithinAt
  apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (w.off c hf hx hs)] with z hz
  exact hz z.1

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma twice (c : Truncation χ) (hs : tsupport χ ⊆ U)
    (hf : ∀ t y, y ∉ tsupport χ → f t y = 0)
    (hc : ContDiff ℝ 2 (f t)) : Twice E (push φ U f t) := by
  intro x
  by_cases hx : x ∈ φ '' U
  · obtain ⟨y,hy,rfl⟩ := hx
    apply (w.regular hy).twice w.smooth
    apply (hc.contDiffAt (x := y)).congr_of_eventuallyEq
    filter_upwards [w.domain.mem_nhds hy] with z hz using w.value hz f t
  have hm := (chartAt E x).symm.continuousAt ((chartAt E x).map_source (mem_chart_source _ _))
  have ht := w.off c hf hx hs
  rw [← (chartAt E x).left_inv (mem_chart_source _ _)] at ht
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [hm.eventually ht] with y hy using hy t
end Window
end
end PolarHeat.Riemann
