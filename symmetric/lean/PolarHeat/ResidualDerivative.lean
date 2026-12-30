/-
Differentiation of the Duhamel error through translated trial functions.
-/
import PolarHeat.ResidualIsometry
import PolarHeat.UniformQuotient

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

variable {z w : ℝ}

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem Residual.derivative (k : HeatKernel E μ K) {e : ℝ → X ≃ᵢ X}
    (hc : Continuous (fun z : ℝ × X => e z.1 z.2)) (h₀ : ∀ y, e 0 y = y)
    (hf : ∀ s : ℝ, 0 < s → ∀ y r, HasDerivAt (fun a => f s (e a y)) (g s (e r y)) r)
    (hg : Fades g) {V : ℝ → ℝ} (hv : HasDerivAt V z 0)
    (h : ∀ r, Residual E μ K t (e r x) f (V r)) :
    Residual E μ K t x g z := by
  have h₁ := h 0
  rw [h₀] at h₁
  apply Residual.closed
  intro ε he
  obtain ⟨r,hr,hq⟩ := ((Metric.tendsto_nhds.mp hv.tendsto_slope_zero_right ε he).and
    (hg.quotient hc h₀ hf t he)).exists
  have hh := (((h r).move (e r) k).sub h₁ k).smul k r⁻¹
  exact ⟨_,_,hh,by simpa [Real.dist_eq,smul_eq_mul] using hr.le,hq⟩
end
end PolarHeat.Riemann
