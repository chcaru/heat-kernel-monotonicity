/-
The intrinsic path metric has the topology of the embedding. All lengths are measured with the prescribed ambient normalization.
-/
import PolarHeat.InducedImmersion

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace ChordAtlas

variable [IsManifold 𝓘(ℝ,E) ∞ X] [ConnectedSpace X] {b : X → H}

abbrev intrinsic (h : Normalized E b) : MetricSpace X := by
  letI := (speeds h).tensor
  haveI := (speeds h).continuous_tensor
  exact pathMetric E X

theorem agrees (h : Normalized E b) :
    letI := (speeds h).tensor
    letI := intrinsic h
    IsRiemannianManifold 𝓘(ℝ,E) X ∧ Induced E b := by
  letI := (speeds h).tensor
  haveI := (speeds h).continuous_tensor
  have a := h.chord.injective
  have c := smooth_image h
  have d := norm_image h
  letI := intrinsic h
  exact ⟨pathMetric_agrees E X,a,c,d⟩

end ChordAtlas
end
end PolarHeat.Riemann
