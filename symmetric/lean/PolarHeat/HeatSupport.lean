/-
The representation of the initial condition forces full support of the reference measure.
-/
import PolarHeat.ClassicalHeat

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable [MeasurableSpace X] {μ : Measure X} {K F : ℝ → X → X → ℝ} {f : X → ℝ}
    {t u : ℝ} {x : X}

namespace HeatKernel

lemma initial (k : HeatKernel E μ K) (hf : Continuous f) (x : X) :
    Tendsto (fun t : ℝ => ∫ y, K t x y * f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  have hc := (k.solves f hf).continuous (x := ((0:ℝ),x)) ⟨Set.self_mem_Ici,Set.mem_univ _⟩
  have h : Tendsto (fun s : ℝ => (s,x)) (𝓝[>] 0)
      (𝓝[Set.Ici (0:ℝ) ×ˢ Set.univ] (0,x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.prodMk continuous_const |>.tendsto _),?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ⟨(show 0 < s from hs).le,Set.mem_univ _⟩
  have ht := hc.tendsto.comp h
  simp only [Function.uncurry_apply_pair] at ht
  have he : action μ K f 0 x = f x := by simp [action]
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change action μ K f t x = _
  simp only [action,if_neg (show 0 < t from ht).ne']

lemma vanishes (k : HeatKernel E μ K) (hf : Continuous f) (h : f =ᵐ[μ] 0) :
    f = 0 := by
  funext x
  apply tendsto_nhds_unique (k.initial hf x)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun t => ?_)
  change 0 = ∫ y, K t x y * f y ∂μ
  rw [← integral_zero X ℝ (μ := μ)]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  simp [hy]

theorem support (k : HeatKernel E μ K) : μ.IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x,hx⟩ he
  obtain ⟨r,hr,hrx⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let f (y) := max (r - dist y x) 0
  have hf : Continuous f := by unfold f; fun_prop
  have he' : f =ᵐ[μ] 0 := by
    filter_upwards [ae_iff.mpr (show μ {y | ¬ y ∉ U} = 0 by simpa using he)] with y hy
    have h : r ≤ dist y x := not_lt.mp (fun h => hy (hrx h))
    exact max_eq_right (sub_nonpos.mpr h)
  have h0 := congrFun (k.vanishes hf he') x
  simp [f,max_eq_left hr.le,hr.ne'] at h0

end HeatKernel
end
end PolarHeat.Riemann
