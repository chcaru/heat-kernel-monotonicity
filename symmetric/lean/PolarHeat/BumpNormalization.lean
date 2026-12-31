/-
Normalize with the actual Riemannian measure and prove positivity of the normalizer.
-/
import PolarHeat.SmallRadialData
import PolarHeat.DistanceTesting

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric
variable (s : Symmetric E X) {x y z : X} {ε r t : ℝ}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)

namespace Seed

def raw (x : X) (r : ℝ) : C(X,ℝ) :=
  ⟨radialAt x (profile r),(profile_cont r).comp (continuous_const.dist continuous_id)⟩

def mass (μ : Measure X) (x : X) (r : ℝ) := ∫ y, raw x r y ∂μ

def shape (μ : Measure X) (x : X) (r d : ℝ) := profile r d / mass μ x r

def data (μ : Measure X) (x : X) (r : ℝ) : C(X,ℝ) :=
  ⟨radialAt x (shape μ x r),(raw x r).continuous.div_const _⟩

include k in
theorem positive [CompactSpace X] (x : X) (r : ℝ) : 0 < mass μ x r := by
  haveI := k.volume.1
  have hn : 0 ≤ ⇑(raw x r) := fun y => Real.smoothTransition.nonneg _
  refine lt_of_le_of_ne (integral_nonneg hn) fun h => ?_
  have hz := k.vanishes (raw x r).continuous
    ((integral_eq_zero_iff_of_nonneg hn (Walk.int (raw x r).continuous μ)).mp h.symm)
  have he : profile r (dist x x) = 0 := congrFun hz x
  simp at he

include k in
theorem unit [CompactSpace X] (x : X) (r : ℝ) : ∫ y, data μ x r y ∂μ = 1 := by
  change ∫ y, raw x r y / mass μ x r ∂μ = 1
  rw [integral_div]
  exact div_self (positive k x r).ne'

end Seed
end
end PolarHeat.Riemann
