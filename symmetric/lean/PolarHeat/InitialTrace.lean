/-
Initial traces tested after heat propagation and the point-source limit.
-/
import PolarHeat.PointEquation
import PolarHeat.PointMass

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

/-- The limit after propagation to any positive time. -/
def Initial (μ : Measure X) (K : ℝ → X → X → ℝ) (u : ℝ → X → ℝ)
    (A : ℝ → X → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ x, Tendsto (fun s => action μ K (u s) (t-s) x) (𝓝[>] 0) (𝓝 (A t x))

theorem Concentrates.initial (h : Concentrates μ u p m) (hu : ∀ t, 0 < t → Continuous (u t))
    (k : HeatKernel E μ K) (q : ∀ t, 0 < t → ∀ x y, K t x y = K t y x) :
    Initial μ K u (fun t x => K t x p * m) := by
  haveI := k.volume.1
  intro t ht x
  let g (s : ℝ) (y : X) := K (t-s) y x
  have hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 (t/2) ×ˢ Set.univ) :=
    (k.trial x).continuous.comp
      (show Continuous (fun z : ℝ × X => (t-z.1,z.2)) by fun_prop).continuousOn
      (fun _ hz => ⟨sub_pos.mpr (hz.1.2.trans_lt (half_lt_self ht)),hz.2⟩)
  have hh := h.test hu (half_pos ht) hg
  rw [show g 0 p = K t x p by simp [g,q t ht p x]] at hh
  refine hh.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  have hts := sub_pos.mpr hs.2
  rw [action,if_neg hts.ne']
  exact integral_congr_ae (ae_of_all μ fun y => congrArg (· * u s y) (q _ hts y x))

variable {A B : ℝ → X → ℝ}

omit [BorelSpace X] in
theorem Initial.sub (a : Initial μ K u A) (d : Initial μ K v B)
    (h : Trial E u f) (j : Trial E v g) (k : HeatKernel E μ K) :
    Initial μ K (u-v) (A-B) := by
  intro t ht x
  refine ((a t ht x).sub (d t ht x)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact (action_sub k (h.time hs.1) (j.time hs.1) (sub_nonneg.mpr hs.2.le) x).symm

omit [BorelSpace X] in
theorem Initial.multiply (a : Initial μ K u A) (h : Trial E u f) (k : HeatKernel E μ K)
    {c : ℝ → ℝ} (hc : Tendsto c (𝓝[>] 0) (𝓝 b)) :
    Initial μ K (fun s x => c s * u s x) (fun t x => b * A t x) := by
  intro t ht x
  refine (hc.mul (a t ht x)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact congrFun (((k.solves _ (h.time hs.1)).smul (c s)).unique
    (k.solves _ (continuous_const.mul (h.time hs.1))) (by simp [action])
    (sub_nonneg.mpr hs.2.le)) x
end
end PolarHeat.Riemann
