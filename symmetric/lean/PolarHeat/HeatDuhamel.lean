/-
A scalar Duhamel bound from the Cauchy problem, without differentiating at time zero.
-/
import PolarHeat.HeatStep
import PolarHeat.HeatContinuity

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

lemma short_majorant (k : HeatKernel E μ K)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 t ×ˢ Set.univ))
    (hs : s ∈ Set.Ico 0 t) (he : 0 < ε) :
    ∃ b > (0:ℝ), s+b ≤ t ∧
      ∀ r ∈ Set.Ioc 0 b, ∀ y, f (s+r) y ≤ action μ K (f s) r y + ε := by
  have hc : Continuous (f s) := hf.comp_continuous (continuous_const.prodMk continuous_id)
    (fun x => ⟨⟨hs.1,hs.2.le⟩,Set.mem_univ x⟩)
  have hv := ((k.solves _ hc).forced t).continuous
  obtain ⟨δ,hδ,hd⟩ := strip_uniform hf (half_pos he)
  obtain ⟨ρ,hρ,hr⟩ := strip_uniform hv (half_pos he)
  obtain ⟨b,hb,hbt⟩ := exists_between
    (lt_min (sub_pos.mpr hs.2) (lt_min hδ hρ))
  obtain ⟨ht,hh⟩ := lt_min_iff.mp hbt
  have hst := (lt_sub_iff_add_lt'.mp ht).le
  refine ⟨b,hb,hst,fun r hx y => ?_⟩
  have ht' := (add_le_add_right hx.2 s).trans hst
  have h₁ := hd (s+r) ⟨add_nonneg hs.1 hx.1.le,ht'⟩ s ⟨hs.1,hs.2.le⟩
    (by simpa [Real.dist_eq,abs_of_pos hx.1] using hx.2.trans_lt (lt_min_iff.mp hh).1) y
  have h₂ := hr 0 ⟨le_rfl,hs.1.trans hs.2.le⟩ r
    ⟨hx.1.le,(le_add_of_nonneg_left hs.1).trans ht'⟩ (by
      simpa [Real.dist_eq,abs_of_pos hx.1] using hx.2.trans_lt (lt_min_iff.mp hh).2) y
  rw [Real.dist_eq,abs_lt] at h₁ h₂
  rw [show action μ K (f s) 0 y = f s y by simp [action]] at h₂
  linarith

/-- Comparison after propagation to the final time. The forcing needs an
upper bound only after averaging it with the remaining heat kernel. -/
theorem Forced.duhamel (h : Forced E u f t) (k : HeatKernel E μ K)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 t ×ˢ Set.univ)) (ht : 0 ≤ t)
    (hb : ∀ s ∈ Set.Ico 0 t, action μ K (f s) (t-s) x ≤ b) :
    u t x ≤ action μ K (u 0) t x + t * b := by
  let F r := action μ K (u r) (t-r) x
  have hc : ContinuousOn F (Set.Icc 0 t) := backward_continuous k h.continuous x
  have hh (a : ℝ) (ha : b < a) : u t x ≤ action μ K (u 0) t x + t * a := by
    have hm : ContinuousOn (fun s => F s - s*a) (Set.Icc 0 t) :=
      hc.sub (continuous_id.mul continuous_const).continuousOn
    obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_rfl,ht⟩ hm
    rcases hs.2.eq_or_lt with hst | hst
    · have h₀ : F s - s*a ≤ F 0 - 0*a := hmin (a := 0) ⟨le_rfl,ht⟩
      change s = t at hst
      rw [hst] at h₀
      simp only [F,sub_self,show action μ K (u t) 0 x = u t x by simp [action],
        sub_zero,zero_mul] at h₀
      linarith
    have hpos : s ∈ Set.Ico 0 t := ⟨hs.1,hst⟩
    obtain ⟨δ,hδ,hδt,hv⟩ := short_majorant k hf hpos (half_pos (sub_pos.mpr ha))
    have hx := h.step k hs.1 hδ.le hδt
      (hf.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hs,Set.mem_univ y⟩))
      hv x
    have hl : F s - s*a ≤ F (s+δ) - (s+δ)*a := hmin (a := s+δ) ⟨add_nonneg hs.1 hδ.le,hδt⟩
    unfold F at hl
    nlinarith [mul_lt_mul_of_pos_left
      (show action μ K (f s) (t-s) x + (a-b)/2 < a by linarith [hb s hpos]) hδ]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_const_nhds (x := action μ K (u 0) t x)).add
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi b) (tendsto_id (x := 𝓝 b))).const_mul t))
    (by filter_upwards [self_mem_nhdsWithin] with a ha; exact hh a ha)
end
end PolarHeat.Riemann
