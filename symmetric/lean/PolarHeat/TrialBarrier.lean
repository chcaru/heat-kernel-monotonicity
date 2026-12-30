/-
Two-sided comparators for residuals and positivity of the point mass from a diagonal test.
-/
import PolarHeat.InitialTrace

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

variable {A B : ℝ → X → ℝ}

lemma action_mono (k : HeatKernel E μ K) {a d : X → ℝ} (ha : Continuous a) (hd : Continuous d)
    (he : ∀ y, a y ≤ d y) (ht : 0 ≤ t) (x : X) :
    action μ K a t x ≤ action μ K d t x :=
  (k.solves _ ha).compare (k.solves _ hd) (fun y => by simpa [action] using he y) ht x

lemma action_smul (k : HeatKernel E μ K) {a : X → ℝ} (ha : Continuous a)
    (c : ℝ) (ht : 0 ≤ t) (x : X) :
    action μ K (fun y => c * a y) t x = c * action μ K a t x :=
  congrFun ((k.solves _ (continuous_const.mul ha)).unique
    ((k.solves _ ha).smul c) (by simp [action]) ht) x

theorem Trial.sandwich (h : Trial E u f) (a : Initial μ K u A)
    (j : Trial E v g) (d : Initial μ K v B) (k : HeatKernel E μ K)
    (ht : 0 < t)
    (hb : ∀ s ∈ Set.Ioo 0 t,
      |action μ K (f s) (t-s) x| ≤ action μ K (g s) (t-s) x + b) :
    |u t x - A t x| ≤ v t x - B t x + t*b := by
  have hh := (h.sub j).duhamel k ht ((a.sub d h j k) t ht x) (b := b) (by
    intro s hs
    rw [Pi.sub_apply,action_sub k (h.force hs.1) (j.force hs.1) (sub_nonneg.mpr hs.2.le)]
    linarith [(abs_le.mp (hb s hs)).2])
  have hi := (h.sub h).sub h
  have ha := (a.sub a h h k).sub a (h.sub h) h k
  have hl := (hi.sub j).duhamel k ht ((ha.sub d hi j k) t ht x) (b := b) (by
    intro s hs
    have hn := sub_nonneg.mpr hs.2.le
    rw [Pi.sub_apply,action_sub k (hi.force hs.1) (j.force hs.1) hn,Pi.sub_apply,
      action_sub k ((h.sub h).force hs.1) (h.force hs.1) hn,Pi.sub_apply,
      action_sub k (h.force hs.1) (h.force hs.1) hn]
    linarith [(abs_le.mp (hb s hs)).1])
  simp only [Pi.sub_apply] at hh hl
  rw [abs_le]
  constructor <;> linarith

theorem Trial.positive_mass {p : X} (h : Trial E u f) (k : HeatKernel E μ K)
    (a : Initial μ K u (fun t x => K t x p * b)) (ht : 0 < t)
    (hb : ∀ s ∈ Set.Ioo 0 t, ∀ y, f s y ≤ ε) (hd : t * ε < u t p)
    (hn : 0 ≤ K t p p) : 0 < b := by
  have hh := h.scalar k ht (a t ht p) hb
  by_contra! he
  linarith [mul_nonpos_of_nonneg_of_nonpos hn he]
end
end PolarHeat.Riemann
