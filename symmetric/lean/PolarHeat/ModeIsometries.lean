/-
Uniform, unitary action of translations on each full eigenspace.
-/
import PolarHeat.EvaluationDimension
import PolarHeat.StrongAction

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

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem rotate (s : Symmetric E X) (T : Translation X V) (h : T.Action)
    (he : ∀ v, ∃ e : X ≃ᵢ X, T.move v = e) (i : Rate E X) :
    ∃ A : Orbit V (D.Fiber i), A.Energy i.1 ∧
      ∀ v y, D.evaluation i (T.move v y) = A.U v (D.evaluation i y) := by
  have d := (D.geometry s).dirichlet i
  have g (v) (x y : X) : Inner.inner ℂ (D.evaluation i (T.move v x))
      (D.evaluation i (T.move v y)) = Inner.inner ℂ (D.evaluation i x) (D.evaluation i y) := by
    obtain ⟨e,hv⟩ := he v
    rw [hv,D.gram,D.gram,D.fixed]
  exact d.orbit h (d.regular h g) g

end Decomposition

end
end PolarHeat.Riemann.Modes
