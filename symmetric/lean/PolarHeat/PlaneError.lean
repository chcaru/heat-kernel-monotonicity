/-
Simultaneous bounds on the value and both spatial derivatives of a solution error.
-/
import PolarHeat.MovingPlane
import PolarHeat.WindowRelative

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

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] {i : D →ₗᵢ[ℝ] T} {y : D}

/-- Spatial errors of order two relative to a Gaussian, with any prescribed
time order. Each fixed direction or pair can use its own neighborhood. -/
structure JetError (L V : ℝ → D → ℝ) (b : ℕ) : Prop where
  twice : ∀ t, 0 < t → ContDiff ℝ 2 (V t)
  value : ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 (0:D), |V p.1 p.2| ≤ p.1^b * L p.1 p.2
  first : ∀ u, ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 (0:D),
    |fderiv ℝ (V p.1) p.2 u| ≤ p.1^b * L p.1 p.2
  mixed : ∀ u v, ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 (0:D),
    |second (V p.1) p.2 u v| ≤ p.1^b * L p.1 p.2

namespace Window
variable (w : Window E φ g U)
    [CompactSpace X] [MeasurableSpace X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    {μ : Measure X} {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)
    (c : Truncation χ) (hs : tsupport χ ⊆ U) (m : MovingPlane E φ i)
    {V : D → ℝ} {b j : ℕ}

include w k c hs m

variable [BorelSpace X] (q : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)
include q

omit [FiniteDimensional ℝ D] in
theorem jets {W : ℝ → D → ℝ} (hf : ErrorForm U χ n j f)
    (hn : j + 2 + b < n) (hd : halfDim T < b)
    (hw : ∀ t, 0 < t → ContDiff ℝ 2 (W t))
    (hr : ∀ t, ∀ y, Residual E μ K t (φ (i y)) (push φ U f) (W t y)) :
    JetError (fun t y => leader t (i y)) W b := by
  refine ⟨hw,?_,?_,?_⟩
  · filter_upwards [w.relative k c hs q hf (by omega) hd i] with p hp using hp _ (hr _ _)
  · intro u
    filter_upwards [w.relative k c hs q (w.motion (m.flow u) hf) (by omega) hd i,
      prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp ht
    exact hp _ (w.first k c hs m hf (by omega) hd
      ((hw p.1 ht.1).differentiable (by norm_num)) (hr p.1) u p.2)
  intro u v
  filter_upwards [w.relative k c hs q (w.motion (m.flow u) (w.motion (m.flow v) hf)) hn hd i,
    prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp ht
  exact hp _ (w.mixed k c hs m hf hn hd (hw p.1 ht.1) (hr p.1) u v p.2)
end Window
end
end PolarHeat.Riemann
