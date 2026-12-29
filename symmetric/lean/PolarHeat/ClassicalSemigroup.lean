/-
The classical heat kernel satisfies the semigroup identity by time translation and uniqueness.
-/
import PolarHeat.HeatUniqueness

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

lemma Solution.shift {u : ℝ → X → ℝ} (h : Solution E u) {s : ℝ} (hs : 0 ≤ s) :
    Solution E (fun t => u (t+s)) where
  continuous := h.continuous.comp
    (show ContinuousOn (fun z : ℝ × X => (z.1+s,z.2)) _ from
      (by fun_prop : Continuous (fun z : ℝ × X => (z.1+s,z.2))).continuousOn)
    (fun _ hz => ⟨add_nonneg hz.1 hs,Set.mem_univ _⟩)
  twice _ ht := h.twice _ (add_pos_of_pos_of_nonneg ht hs)
  equation t ht x := by
    have h₁ := (h.equation _ (add_pos_of_pos_of_nonneg ht hs) x).comp_of_eq t
      ((hasDerivAt_id' t).add_const s) rfl
    rw [mul_one] at h₁
    exact h₁

lemma Solution.slice {u : ℝ → X → ℝ} (h : Solution E u) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (u s) := h.continuous.comp_continuous
      (continuous_const.prodMk continuous_id) (fun x => ⟨hs,Set.mem_univ x⟩)


variable [MeasurableSpace X] {μ : Measure X} {K F : ℝ → X → X → ℝ} {f : X → ℝ}
    {t u : ℝ} {x : X}

namespace HeatKernel

variable [CompactSpace X] {s : ℝ}

lemma action_add (k : HeatKernel E μ K) (ht : 0 ≤ t) (hs : 0 ≤ s) (hf : Continuous f) :
    action μ K f (t+s) = action μ K (action μ K f s) t := by
  have h := k.solves f hf
  exact (h.shift hs).unique (k.solves _ (h.slice hs)) (fun x => by simp [action]) ht

theorem law [BorelSpace X] (k : HeatKernel E μ K) (ht : 0 < t) (hs : 0 < s) (x y : X) :
    K (t+s) x y = ∫ z, K t x z * K s z y ∂μ := by
  haveI := k.volume.1
  have hc : Continuous (Function.uncurry fun y z => K t x z * K s z y) :=
    ((k.row ht x).comp continuous_snd).mul ((k.continuous _ hs).comp continuous_swap)
  have hc' : Continuous (fun y => ∫ z, K t x z * K s z y ∂μ) := by
    simpa only [setIntegral_univ] using! continuous_parametric_integral_of_continuous (μ := μ)
      hc isCompact_univ
  refine congrFun (k.test_ext (k.row (add_pos ht hs) x) hc' ?_) y
  intro f hf
  have hu := congrFun (k.action_add ht.le hs.le hf) x
  simp only [action,if_neg ht.ne',if_neg hs.ne',if_neg (add_pos ht hs).ne'] at hu
  rw [hu]
  have hF : Continuous (Function.uncurry fun y z => K t x z * K s z y * f y) :=
    hc.mul (hf.comp continuous_fst)
  simp only [← integral_mul_const,← integral_const_mul]
  symm
  simpa only [mul_assoc] using integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := μ)
    hF (HasCompactSupport.of_compactSpace _)

end HeatKernel
end
end PolarHeat.Riemann
