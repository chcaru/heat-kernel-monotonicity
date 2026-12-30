/-
Existence of the limiting total mass without a coordinate change of volume.
-/
import PolarHeat.TrialMean

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    {s b : ℝ} {x : X} {ε : ℝ}

variable [BorelSpace X]

lemma initial_limit {a : ℝ → ℝ} (h : ∃ C, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Ioc 0 t,
    dist (a t) (a s) ≤ (t-s) * C) : ∃ m, Tendsto a (𝓝[>] 0) (𝓝 m) := by
  obtain ⟨C,hC⟩ := h
  change ∃ m, map a (𝓝[>] 0) ≤ 𝓝 m
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro η he
  have hc : Tendsto (fun t : ℝ => t * |C|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const |C|
  let A := {t : ℝ | 0 < t ∧ t * |C| < η ∧
    ∀ s ∈ Set.Ioc 0 t, dist (a t) (a s) ≤ (t-s) * C}
  have hA : A ∈ 𝓝[>] (0:ℝ) := by
    filter_upwards [self_mem_nhdsWithin,hc.eventually (gt_mem_nhds he),hC] with t ht hp h₁
    exact ⟨ht,hp,h₁⟩
  have hd {s t : ℝ} (ht : t ∈ A) (hs : s ∈ A) (hst : s ≤ t) : dist (a t) (a s) < η :=
    (ht.2.2 s ⟨hs.1,hst⟩).trans_lt ((mul_le_mul_of_nonneg_left (le_abs_self C)
      (sub_nonneg.mpr hst)).trans_lt ((mul_le_mul_of_nonneg_right (sub_le_self t hs.1.le)
      (abs_nonneg C)).trans_lt ht.2.1))
  refine ⟨a '' A,image_mem_map hA,?_⟩
  rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs,rfl⟩
  rcases le_total s t with h|h
  · exact hd ht hs h
  rw [dist_comm]
  exact hd hs ht h

theorem Trial.mass_limit (h : Trial E u f) (k : HeatKernel E μ K)
    (q : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)
    (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, |f t x| ≤ b) :
    ∃ m, Tendsto (fun t => ∫ x, u t x ∂μ) (𝓝[>] (0:ℝ)) (𝓝 m) := by
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  apply initial_limit
  refine ⟨b,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht s hs
  exact h.mean k q hs.1 hs.2 fun _ hr =>
    hd ⟨hs.1.trans hr.1,hr.2.trans_lt ht.2⟩
end
end PolarHeat.Riemann
