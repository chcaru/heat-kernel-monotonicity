/-
A bounded residual gives a Lipschitz bound on the total mass down to time zero.
-/
import PolarHeat.TrialDuhamel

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

namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

lemma mean_action (q : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)
    {a : X → ℝ} (ha : Continuous a) (ht : 0 ≤ t) :
    (∫ x, action μ K a t x ∂μ) = ∫ x, a x ∂μ := by
  haveI := k.volume.1
  rcases ht.eq_or_lt with rfl|hp
  · simp [action]
  simp only [action,if_neg hp.ne']
  have hc : Continuous (Function.uncurry fun x y => K t x y * a y) :=
    (k.continuous t hp).mul (ha.comp continuous_snd)
  rw [integral_integral_swap_of_hasCompactSupport hc (HasCompactSupport.of_compactSpace _)]
  apply integral_congr_ae
  filter_upwards with y
  rw [integral_mul_const,show (fun x => K t x y) = K t y from funext fun x => q t hp x y,
    k.unit hp y,one_mul]

end HeatKernel

omit [BorelSpace X] in
theorem Trial.local_bound (h : Trial E u f) (k : HeatKernel E μ K)
    (hs : 0 < s) (ht : s ≤ t) (hf : ∀ r ∈ Set.Ioc s t, ∀ x, |f r x| ≤ b) (x : X) :
    |u t x - action μ K (u s) (t-s) x| ≤ (t-s) * b := by
  have hw := (h.advance hs (t-s)).1
  have ha := (k.solves _ (h.time hs)).forced (t-s)
  have hc := (constant (E := E) (X := X) b).linear (t-s)
  have hl := (hw.sub ha).compare hc (by simp [action]) (fun r hr y => by
    simp only [Pi.sub_apply,Pi.zero_apply,sub_zero]
    exact (abs_le.mp (hf _ ⟨lt_add_of_pos_right _ hr.1,le_sub_iff_add_le'.mp hr.2⟩ y)).2)
    (sub_nonneg.mpr ht) x
  have hu := (ha.sub hw).compare hc (by simp [action]) (fun r hr y => by
    simp only [Pi.sub_apply,Pi.zero_apply,zero_sub]
    exact neg_le.mpr (abs_le.mp (hf _ ⟨lt_add_of_pos_right _ hr.1,
        le_sub_iff_add_le'.mp hr.2⟩ y)).1) (sub_nonneg.mpr ht) x
  simp only [Pi.sub_apply,add_sub_cancel] at hl hu
  exact abs_sub_le_iff.mpr ⟨hl,hu⟩

theorem Trial.mean (h : Trial E u f) (k : HeatKernel E μ K)
    (q : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)
    (hs : 0 < s) (ht : s ≤ t) (hf : ∀ r ∈ Set.Ioc s t, ∀ x, |f r x| ≤ b) :
    dist (∫ x, u t x ∂μ) (∫ x, u s x ∂μ) ≤ (t-s) * b := by
  haveI := k.volume.1
  rw [Real.dist_eq,← k.mean_action q (h.time hs) (sub_nonneg.mpr ht),
    ← integral_sub (Walk.int (h.time (hs.trans_le ht)) μ)
      (Walk.int ((k.solves _ (h.time hs)).slice (sub_nonneg.mpr ht)) μ)]
  simpa [Real.norm_eq_abs] using! norm_integral_le_of_norm_le_const
    (μ := μ) (f := fun y => u t y - action μ K (u s) (t-s) y)
    (ae_of_all μ fun y => by rw [Real.norm_eq_abs]; exact h.local_bound k hs ht hf y)
end
end PolarHeat.Riemann
