/-
Local relative estimates in every linearly embedded subspace.
-/
import PolarHeat.WindowDerivative
import PolarHeat.AbsorbError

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

theorem relative [BorelSpace X] (q : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)
    (hf : ErrorForm U χ n j f) (hn : j + b < n) (hd : halfDim T < b)
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (i : D →ₗᵢ[ℝ] T) :
    ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 (0:D), ∀ z,
      Residual E μ K p.1 (φ (i p.2)) (push φ U f) z →
        |z| ≤ p.1^b * leader p.1 (i p.2) := by
  obtain ⟨R,hR,hr⟩ := w.control k c hs q hf hn hd
  obtain ⟨r,hp,ha⟩ := relative_error w.normalized c hR b
  have hi : Tendsto i (𝓝 0) (𝓝 0) := by simpa using i.continuous.tendsto 0
  filter_upwards [prod_mem_prod (hr.and ha)
    (hi ((inter_mem (w.domain.mem_nhds w.origin) (ball_mem_nhds _ hp))))]
    with p hh z hz
  have hv := hh.1.1 (φ (i p.2)) z hz
  rw [w.value (show i p.2 ∈ U from hh.2.1)] at hv
  exact hv.trans (hh.1.2 (i p.2) hh.2.2)
end Window
end
end PolarHeat.Riemann
