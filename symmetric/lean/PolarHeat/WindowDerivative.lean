/-
Differentiate residual comparisons along motions and apply the positive barrier.
-/
import PolarHeat.WindowForce
import PolarHeat.ResidualDerivative
import PolarHeat.WindowTrial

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
variable {j b l : ℕ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) (c : Truncation χ) (hs : tsupport χ ⊆ U)
include k c hs

theorem differentiate [IsRiemannianManifold 𝓘(ℝ,E) X] (e : Motion E φ)
    (hf : ErrorForm U χ n j f) (hn : j + 1 + b < n) (hd : halfDim T < b)
    {V : ℝ → ℝ} {z : ℝ} (hv : HasDerivAt V z 0)
    (h : ∀ r, Residual E μ K t (e.e r x) (push φ U f) (V r)) :
    Residual E μ K t x (push φ U (e.slope U f)) z := by
  have ha := w.motion e hf
  refine Residual.derivative k e.continuous e.zero ?_
    (w.push_fades c hs ha.1 (ha.fades w.domain w.normalized c hs hn hd)) hv h
  intro s ht
  exact e.slope_eq w c hs hf.1 (fun y hy =>
    (amplitude_slice (hf.smooth w.domain ht hy)).differentiableAt (by simp))

theorem control [BorelSpace X] (q : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)
    (hf : ErrorForm U χ n j f) (hn : j + b < n) (hd : halfDim T < b) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x z,
      Residual E μ K t x (push φ U f) z →
        |z| ≤ t^(b+1) * push φ U (cutoff g χ (b+1)) t x + t * Real.exp (-R/(4*t)) := by
  obtain ⟨R,C,h⟩ := w.trial c hs hd
  obtain ⟨m,_,a⟩ := h.initial k q
  have hh := w.push_fades c hs hf.1 (hf.fades w.domain w.normalized c hs hn hd)
  refine Residual.control k h.toTrial a (h.bound.mono fun _ ht y => (ht y).1)
    (w.push_control c hs hf hn _) ⟨R,h.gap,h.error.mono fun _ ht y => (ht y).2⟩ ?_
  intro s hp
  apply continuous_iff_continuousAt.mpr
  exact fun y => (hh.1 s hp y).comp (f := fun x => (s,x))
    (continuousAt_const.prodMk continuousAt_id)
end Window
end
end PolarHeat.Riemann
