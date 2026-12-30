/-
Transport first and mixed derivatives in commuting translation coordinates.
-/
import PolarHeat.WindowDerivative
import PolarHeat.SecondRules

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

/-- A linear family of parameters whose translations extend to
one-parameter groups of isometries. -/
structure MovingPlane (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    {D T : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] (φ : T → X) (i : D →ₗᵢ[ℝ] T) where
  flow : D → Motion E φ
  move : ∀ v t y, (flow v).e t (φ (i y)) = φ (i (y + t • v))

namespace Window
variable (w : Window E φ g U)
    [CompactSpace X] [MeasurableSpace X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    {μ : Measure X} {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)
    (c : Truncation χ) (hs : tsupport χ ⊆ U) (m : MovingPlane E φ i)
    {V : D → ℝ} {b j : ℕ}

include w k c hs m

omit [FiniteDimensional ℝ D] in
lemma first (hf : ErrorForm U χ n j f) (hn : j + 1 + b < n) (hd : halfDim T < b)
    (hv : Differentiable ℝ V)
    (hr : ∀ y, Residual E μ K t (φ (i y)) (push φ U f) (V y)) (u y : D) :
    Residual E μ K t (φ (i y)) (push φ U ((m.flow u).slope U f)) (fderiv ℝ V y u) := by
  apply w.differentiate k c hs (m.flow u) hf hn hd (fixed_line (hv y) u)
  intro r
  rw [m.move]
  exact hr _

omit [FiniteDimensional ℝ D] in
lemma mixed (hf : ErrorForm U χ n j f) (hn : j + 2 + b < n) (hd : halfDim T < b)
    (hv : ContDiff ℝ 2 V)
    (hr : ∀ y, Residual E μ K t (φ (i y)) (push φ U f) (V y)) (u v y : D) :
    Residual E μ K t (φ (i y))
      (push φ U ((m.flow u).slope U ((m.flow v).slope U f))) (second V y u v) := by
  apply w.differentiate k c hs (m.flow u) (w.motion (m.flow v) hf) hn hd
    (fixed_second hv y u v)
  intro r
  rw [m.move]
  exact w.first k c hs m hf (by omega) hd (hv.differentiable (by norm_num)) hr v _
end Window
end
end PolarHeat.Riemann
