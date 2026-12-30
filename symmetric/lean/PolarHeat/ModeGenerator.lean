/-
Operator norm bound and infinitesimal pullback on eigenfunctions.
-/
import PolarHeat.FlowEntire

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

theorem action_bound (i : Rate E X) :
    ∃ G : D.Fiber i →L[ℂ] D.Fiber i, ‖G‖ ≤ C * Real.sqrt i.1 ∧
      ∀ a x, HasDerivAt (fun u => component (D.evaluation i) a (U u x))
        (component (D.evaluation i) (G a) x) 0 := by
  obtain ⟨A,_,h,hg⟩ := D.scaled s U h₀ h₁ hc hs i
  refine ⟨-(A.tangent C).toContinuousLinearMap,by rwa [norm_neg],fun a x => ?_⟩
  have ht : HasDerivAt (fun u => D.evaluation i (U u x)) (A.tangent C (D.evaluation i x)) 0 := by
    simp only [h]
    exact A.initial C _
  have hh := ht.inner ℂ (hasDerivAt_const (0:ℝ) a)
  rw [h₀,inner_zero_right,zero_add,eq_neg_of_add_eq_zero_right (A.skew _ _ _),← inner_neg_right] at hh
  exact hh

end Decomposition

end
end PolarHeat.Riemann.Modes
