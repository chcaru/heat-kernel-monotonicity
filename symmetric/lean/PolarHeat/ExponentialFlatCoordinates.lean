/-
Geodesic endpoints on a curvature-flat subspace are the orbit chart.
-/
import PolarHeat.ExponentialFlatImage

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

attribute [local instance] tangentFinite

open Metric Set

variable (x : X) (F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x))

include R h

theorem image_eq : axisImage E x F = range ((R.orbit h x).chart F) := by
  ext y
  constructor
  · rintro ⟨v,hv,he⟩
    exact ⟨⟨v,hv⟩,((R.endpoint h x v).mp he).symm⟩
  rintro ⟨v,rfl⟩
  exact ⟨v.val,v.property,(R.endpoint h x v).mpr rfl⟩

theorem axes_iff : FlatAxes E x F.subtypeₗᵢ ↔ (R.pair h x).Flat F := by
  rw [R.flat_iff h x F.subtypeₗᵢ]
  change (R.pair h x).Flat F.subtype.range ↔ _
  rw [Submodule.range_subtype]

end Reflections
end
end PolarHeat.Riemann
