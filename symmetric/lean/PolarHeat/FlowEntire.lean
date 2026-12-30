/-
Dimension bound, normal convergence, and the exact real restriction of the complex heat series.
-/
import PolarHeat.FlowBand
import PolarHeat.DiagonalDifference

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {r : ℝ}

attribute [local instance] Decomposition.normed Decomposition.inner Decomposition.fdim

namespace Decomposition
variable (D : Decomposition E μ)
open Module InnerProductSpace

variable {t : ℝ}

variable (s : Symmetric E X) {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

variable (U : ℝ → X ≃ᵢ X) (h₀ : ∀ x, U 0 x = x)
    (h₁ : ∀ u v x, U (u+v) x = U u (U v x)) {C : ℝ} (hc : 0 ≤ C)
    (hs : ∀ x u, dist x (U u x) ≤ |u| * C)

def Entire (K : ℝ → X → X → ℝ) (U : ℝ → X ≃ᵢ X) (C : ℝ) (x : X) (t : ℝ) :=
  ∃ F : Rate E X → ℂ → ℂ,
    (∀ i, Differentiable ℂ (F i)) ∧
    (∀ i (u : ℝ), F i u = ((D.kernel i x (U u x) * Real.exp (-i.1*t) : ℝ) : ℂ)) ∧
    (∀ i z, ‖F i z‖ ≤ (finrank ℝ (space E X i.1) : ℝ) *
      Real.exp (-i.1*t + ‖z‖ * C * Real.sqrt i.1)) ∧
    (∀ R : ℝ, TendstoUniformlyOn (fun a : Finset (Rate E X) => fun z => ∑ i ∈ a, F i z)
      (fun z => ∑' i, F i z) atTop (Metric.closedBall 0 R)) ∧
    AnalyticOnNhd ℂ (fun z => ∑' i, F i z) Set.univ ∧
    ∀ u : ℝ, HasSum (fun i => F i u) (K t x (U u x) : ℂ)

include s k h₀ h₁ hc hs

theorem flow_entire (x : X) (ht : 0 < t) : D.Entire K U C x t := by
  choose B hr hm hb using D.flow_band s U h₀ h₁ hc hs x
  have ha (i) : 0 ≤ (B i).rate := (hr i).symm ▸ nonneg i
  have hd : Summable fun i => (B i).mass * Real.exp (-(B i).rate * (t/2)) := by
    simp only [hr,hm]
    simpa only [pow_zero,mul_one] using D.trace (half_pos ht) 0
  obtain ⟨hf,hu⟩ := entire_series B C ha ht hd
  have hx (i) (u : ℝ) : (B i).wave t C u =
      ((D.kernel i x (U u x) * Real.exp (-i.1*t) : ℝ) : ℂ) := by
    rw [Band.wave_real,smul_eq_mul,hb,hr]
  refine ⟨fun i => (B i).wave t C,fun i => (B i).wave_smooth _ _,hx,?_,hu,hf,?_⟩
  · intro i z
    simpa only [hr,hm,D.dimension,Real.norm_of_nonneg hc] using (B i).wave_bound t C z
  intro u
  rw [k.unique (D.classical s k.volume) ht]
  exact (Complex.hasSum_ofReal.mpr (D.heat_sum ht x (U u x))).congr_fun fun i => hx i u

end Decomposition

end
end PolarHeat.Riemann.Modes
