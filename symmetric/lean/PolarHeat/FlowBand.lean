/-
The orbital contribution of each classical Laplace eigenspace.
-/
import PolarHeat.FlowGenerator
import PolarHeat.EntireSeries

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

include s h₀ h₁ hc hs

theorem flow_band (x : X) (i : Rate E X) :
    ∃ B : Band ℝ, B.rate = i.1 ∧ B.mass = D.size i ∧
      ∀ u : ℝ, B.value (u * C) = D.kernel i x (U u x) := by
  obtain ⟨A,ha,h,-⟩ := D.scaled s U h₀ h₁ hc hs i
  obtain ⟨B,hr,hm,hb⟩ := A.decompose (D.evaluation i x) (nonneg i) ha
  refine ⟨B,hr,hm.trans (D.eval_norm i x),fun u => ?_⟩
  rw [hb,← h,D.gram,Complex.ofReal_re]

end Decomposition

end
end PolarHeat.Riemann.Modes
