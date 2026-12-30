/-
Supremum of the Killing field norm in the operator and complex extension bounds.
-/
import PolarHeat.ModeGenerator
import PolarHeat.KillingSpeed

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

def speed (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    (U : ℝ → X ≃ᵢ X) (x : X) :=
  ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t => U t x) 0 1‖

include s k h₀ h₁

theorem killing (hd : ∀ x, MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t => U t x) 0)
    (hb : BddAbove (Set.range (speed E U))) :
    let c := ⨆ x, speed E U x
    (∀ i : Rate E X, ∃ G : D.Fiber i →L[ℂ] D.Fiber i, ‖G‖ ≤ c * Real.sqrt i.1 ∧
      ∀ a x, HasDerivAt (fun u => component (D.evaluation i) a (U u x))
        (component (D.evaluation i) (G a) x) 0) ∧
    ∀ x t, 0 < t → D.Entire K U c x t := by
  intro c
  obtain ⟨x,-⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp)
  have hc : 0 ≤ c := (show 0 ≤ speed E U x from norm_nonneg _).trans (le_ciSup hb x)
  have hv (x u) : dist x (U u x) ≤ |u| * c :=
    (flow_bound U h₀ h₁ x (hd x) u).trans (mul_le_mul_of_nonneg_left
      (le_ciSup hb x) (abs_nonneg _))
  exact ⟨D.action_bound s U h₀ h₁ hc hv,fun y _ ht => D.flow_entire s k U h₀ h₁ hc hv y ht⟩

end Decomposition

end
end PolarHeat.Riemann.Modes
