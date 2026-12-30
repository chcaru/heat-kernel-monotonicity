/-
Global positive sum of squared evaluation differences for the classical kernel.
-/
import PolarHeat.EvaluationDimension
import PolarHeat.DiagonalPeak
import PolarHeat.ClassicalWalk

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
include s k

theorem diagonal_gap (ht : 0 < t) {x y : X} (hn : x ≠ y) :
    HasSum (fun i : Rate E X => (1/2:ℝ) * ‖D.evaluation i x - D.evaluation i y‖^2 *
      Real.exp (-i.1*t)) (K t x x - K t x y) ∧ K t x y < K t x x := by
  have hk := D.classical s k.volume
  obtain ⟨R⟩ := s.reflections
  obtain ⟨p⟩ := s.resolved hk
  rw [k.unique hk ht]
  constructor
  · refine ((D.heat_sum ht x x).sub (D.heat_sum ht x y)).congr_fun fun i => ?_
    rw [← sub_mul,D.gap]
  apply (p.source R.metric R.joined).peak D.resolution ht _ hn
  rw [← (D.heat_sum ht y y).tsum_eq,← (D.heat_sum ht x x).tsum_eq]
  exact tsum_congr fun i => by rw [D.self,D.self]

end Decomposition

end
end PolarHeat.Riemann.Modes
