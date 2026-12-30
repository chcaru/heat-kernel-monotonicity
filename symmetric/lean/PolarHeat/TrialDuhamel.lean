/-
Comparison with a singular initial trace, pointwise after propagation.
-/
import PolarHeat.HeatDuhamel
import PolarHeat.HeatTrial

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

theorem Trial.duhamel (h : Trial E u f) (k : HeatKernel E μ K) (ht : 0 < t)
    (hi : Tendsto (fun s => action μ K (u s) (t-s) x) (𝓝[>] (0:ℝ)) (𝓝 ε))
    (hb : ∀ s ∈ Set.Ioo 0 t, action μ K (f s) (t-s) x ≤ b) : u t x ≤ ε + t * b := by
  have hd : Tendsto (fun s => t-s) (𝓝[>] (0:ℝ)) (𝓝 t) := by
    simpa using! (tendsto_const_nhds (x := t)).sub
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ))))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (hi.add (hd.mul_const b)) ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  obtain ⟨w,hc⟩ := h.advance hs.1 (t-s)
  have hh := w.duhamel k hc (sub_nonneg.mpr hs.2.le) (x := x) (b := b) (by
    intro r hr
    rw [show t-s-r = t-(s+r) by ring]
    exact hb (s+r) ⟨add_pos_of_pos_of_nonneg hs.1 hr.1,lt_sub_iff_add_lt'.mp hr.2⟩)
  rw [add_sub_cancel,add_zero] at hh
  exact hh

lemma action_sub (k : HeatKernel E μ K) {a d : X → ℝ} (ha : Continuous a) (hd : Continuous d)
    (ht : 0 ≤ t) (x : X) :
    action μ K (a-d) t x = action μ K a t x - action μ K d t x :=
  congrFun ((k.solves _ (ha.sub hd)).unique ((k.solves a ha).sub (k.solves d hd))
    (by simp [action]) ht) x

lemma action_bound (k : HeatKernel E μ K) {a : X → ℝ} (ha : Continuous a) (hb : ∀ y, a y ≤ b)
    (ht : 0 ≤ t) (x : X) : action μ K a t x ≤ b :=
  (k.solves _ ha).compare (constant b) (fun y => by simpa [action] using hb y) ht x

theorem Trial.scalar (h : Trial E u f) (k : HeatKernel E μ K) (ht : 0 < t)
    (hi : Tendsto (fun s => action μ K (u s) (t-s) x) (𝓝[>] (0:ℝ)) (𝓝 ε))
    (hb : ∀ s ∈ Set.Ioo 0 t, ∀ y, f s y ≤ b) : u t x ≤ ε + t * b :=
  h.duhamel k ht hi fun s hs =>
    action_bound k (h.force hs.1) (hb s hs) (sub_nonneg.mpr hs.2.le) x
end
end PolarHeat.Riemann
