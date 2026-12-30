/-
Testing concentrated trial functions against a continuous moving family on a compact space.
-/
import PolarHeat.TrialLimit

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

variable {p : X} {m : ℝ}

structure Concentrates (μ : Measure X) (u : ℝ → X → ℝ) (p : X) (m : ℝ) : Prop where
  positive : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y, 0 ≤ u s y
  mass : Tendsto (fun s => ∫ y, u s y ∂μ) (𝓝[>] (0:ℝ)) (𝓝 m)
  tail : ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y, δ ≤ dist y p → u s y ≤ η

omit [BorelSpace X] in
theorem Concentrates.test_bound (h : Concentrates μ u p m) (ht : 0 < t)
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 t ×ˢ Set.univ)) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y,
      |(g s y - g 0 p) * u s y| ≤ ε * (u s y + 1) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (hg.sub (continuousOn_const (c := g 0 p)))
  have hpos : 0 < |C| + 1 := by positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousOn_iff.mp hg (0,p)
    ⟨⟨le_rfl,ht.le⟩,Set.mem_univ _⟩ ε he
  filter_upwards [Ioo_mem_nhdsGT (lt_min ht hδ),h.positive,h.tail δ hδ _ (div_pos he hpos)]
    with s hs hp hu y
  have hm : (s,y) ∈ Set.Icc (0:ℝ) t ×ˢ (Set.univ : Set X) :=
    ⟨⟨hs.1.le,(lt_min_iff.mp hs.2).1.le⟩,Set.mem_univ _⟩
  rw [abs_mul,abs_of_nonneg (hp y)]
  rcases lt_or_ge (dist y p) δ with hl | hl
  · have hh := hd (s,y) hm (by
      rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hs.1]
      exact max_lt (lt_min_iff.mp hs.2).2 hl)
    rw [Real.dist_eq] at hh
    exact mul_le_mul hh.le (le_add_of_nonneg_right zero_le_one) (hp y) he.le
  have hc : |g s y - g 0 p| ≤ C := by simpa [Real.norm_eq_abs,Function.uncurry] using hC (s,y) hm
  have hi := (le_div_iff₀ hpos).mp (hu y hl)
  exact (mul_le_mul_of_nonneg_right (hc.trans
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))) (hp y)).trans
      (by nlinarith [hp y])

theorem Concentrates.test [IsProbabilityMeasure μ] (h : Concentrates μ u p m)
    (hu : ∀ t, 0 < t → Continuous (u t)) (ht : 0 < t)
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 t ×ˢ Set.univ)) :
    Tendsto (fun s => ∫ y, g s y * u s y ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (g 0 p * m)) := by
  have hl : Tendsto (fun s => ∫ y, (g s y - g 0 p) * u s y ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hp : 0 < |m| + 2 := by positivity
    let δ := ε / (|m| + 2)
    have hδ : 0 < δ := div_pos he hp
    have hh := h.mass.eventually (gt_mem_nhds (show m < |m| + 1 by linarith [le_abs_self m]))
    filter_upwards [hh,h.test_bound ht hg hδ,self_mem_nhdsWithin] with s hs hb hs'
    rw [dist_zero_right]
    have hi := Walk.int (hu s hs') μ
    have hv := norm_integral_le_of_norm_le
      ((hi.add (integrable_const (μ := μ) (1:ℝ))).const_mul δ)
      (f := fun y => (g s y - g 0 p) * u s y)
      (ae_of_all μ fun y => by rw [Real.norm_eq_abs]; exact hb y)
    simp only [Pi.add_apply] at hv
    rw [integral_const_mul,integral_add hi (integrable_const _),integral_const] at hv
    simp only [probReal_univ,one_smul] at hv
    exact hv.trans_lt ((mul_lt_mul_of_pos_left
      (show (∫ y, u s y ∂μ) + 1 < |m| + 2 by linarith) hδ).trans_eq (div_mul_cancel₀ ε hp.ne'))
  have hh := hl.add (h.mass.const_mul (g 0 p))
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  have hc : Continuous (g s) := hg.comp_continuous (continuous_const.prodMk continuous_id)
    (fun y => ⟨⟨hs.1.le,hs.2.le⟩,Set.mem_univ y⟩)
  simp only [sub_mul]
  rw [integral_sub (f := fun y => g s y * u s y) (g := fun y => g 0 p * u s y)
    (Walk.int (hc.mul (hu s hs.1)) μ)
    (Walk.int ((continuous_const (y := g 0 p)).mul (hu s hs.1)) μ),
    integral_const_mul,sub_add_cancel]
end
end PolarHeat.Riemann
