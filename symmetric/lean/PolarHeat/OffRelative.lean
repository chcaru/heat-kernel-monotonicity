/-
Relative Gaussian error on a whole neighborhood of an off-cut endpoint.
-/
import PolarHeat.RelativeRange
import PolarHeat.DetourControl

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

open Real Reflections
variable [BorelSpace X] (M : Symmetric E X) {ρ : ℝ}
include M

theorem off_relative (ha : a ∈ U) (hg : GapAt φ χ a ρ) (hp : 0 < ρ)
    (hf : ErrorForm U χ n j f) (hi : InteriorError U χ n j f)
    (hn : j + b < n) (hd : halfDim T < b)
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (i : D →ₗᵢ[ℝ] T) {y : D} (hy : i y = a) :
    ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 y, ∀ z,
      Residual E μ K p.1 (φ (i p.2)) (push φ U f) z →
        |z| ≤ p.1^b * leader p.1 (i p.2) := by
  have hr := w.off_control k c hs M ha hg hp hf hi hn hd
  have hb := relative_range w.normalized c (show (‖a‖+ρ)^2 < (‖a‖+2*ρ)^2 from
    pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)) b
  have ht : Tendsto i (𝓝 y) (𝓝 a) := hy ▸ i.continuous.tendsto y
  have hx : ∀ᶠ z in 𝓝 y, i z ∈ U ∧ φ (i z) ∈ ball (φ a) ρ ∧ ‖i z‖ ≤ ‖a‖+ρ :=
    (ht.eventually (w.domain.mem_nhds ha)).and
      (((w.smooth.continuous.continuousAt.tendsto.comp ht).eventually (ball_mem_nhds _ hp)).and
        ((ht.norm.eventually (gt_mem_nhds (lt_add_of_pos_right _ hp))).mono fun _ he => le_of_lt he))
  filter_upwards [prod_mem_prod (hr.and hb) hx] with p h z hz
  have hh := h.1.1 (φ (i p.2)) h.2.2.1 z hz
  rw [w.value h.2.1] at hh
  exact hh.trans (h.1.2 _ h.2.2.2)
end Window
end
end PolarHeat.Riemann
