/-
Two differentiated orders relative to the Gaussian near a prescribed regular shortest lift.
-/
import PolarHeat.OffRelative
import PolarHeat.MovingPlane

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
structure AtJets (y : D) (L V : ℝ → D → ℝ) (b : ℕ) : Prop where
  twice : ∀ t, 0 < t → ContDiff ℝ 2 (V t)
  value : ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 y, |V p.1 p.2| ≤ p.1^b * L p.1 p.2
  first : ∀ u, ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 y,
    |fderiv ℝ (V p.1) p.2 u| ≤ p.1^b * L p.1 p.2
  mixed : ∀ u v, ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 y,
    |second (V p.1) p.2 u v| ≤ p.1^b * L p.1 p.2

namespace Window
variable (w : Window E φ g U)
    [CompactSpace X] [MeasurableSpace X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    {μ : Measure X} {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)
    (c : Truncation χ) (hs : tsupport χ ⊆ U) (m : MovingPlane E φ i)
    {V : D → ℝ} {b j : ℕ}

include w k c hs m

variable [BorelSpace X] (M : Symmetric E X) {ρ : ℝ}
include M

omit k c hs m M [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [IsRiemannianManifold 𝓘(ℝ,E) X] [FiniteDimensional ℝ D]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma interior_step (e : Motion E φ) (hf : InteriorError U χ n j f) :
    InteriorError U χ n (j+1) (e.slope U f) :=
  hf.step w.domain (fun _ ha => e.field_smooth w ha)

omit [FiniteDimensional ℝ D] in
theorem off_jets {W : ℝ → D → ℝ} (ha : i y ∈ U) (hg : GapAt φ χ (i y) ρ) (hp : 0 < ρ)
    (hf : ErrorForm U χ n j f) (hi : InteriorError U χ n j f)
    (hn : j + 2 + b < n) (hd : halfDim T < b)
    (hw : ∀ t, 0 < t → ContDiff ℝ 2 (W t))
    (hr : ∀ t, ∀ y, Residual E μ K t (φ (i y)) (push φ U f) (W t y)) :
    AtJets y (fun t y => leader t (i y)) W b := by
  refine ⟨hw,?_,?_,?_⟩
  · filter_upwards [w.off_relative k c hs M ha hg hp hf hi (by omega) hd i rfl] with p hp
      using hp _ (hr _ _)
  · intro u
    filter_upwards [w.off_relative k c hs M ha hg hp (w.motion (m.flow u) hf)
      (w.interior_step (m.flow u) hi) (by omega) hd i rfl,
      prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp ht
    exact hp _ (w.first k c hs m hf (by omega) hd
      ((hw p.1 ht.1).differentiable (by norm_num)) (hr p.1) u p.2)
  intro u v
  filter_upwards [w.off_relative k c hs M ha hg hp (w.motion (m.flow u) (w.motion (m.flow v) hf))
    (w.interior_step (m.flow u) (w.interior_step (m.flow v) hi)) hn hd i rfl,
    prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp ht
  exact hp _ (w.mixed k c hs m hf hn hd (hw p.1 ht.1) (hr p.1) u v p.2)
end Window
end
end PolarHeat.Riemann
