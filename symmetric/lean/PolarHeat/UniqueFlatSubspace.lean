/-
Every maximal flat through a point has one and only one maximal flat tangent space.
-/
import PolarHeat.ExponentialFlatCoordinates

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

theorem flat_at (S : Set X) :
    MaximalFlat S ∧ x ∈ S ↔
      ∃! F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x), FlatAxes E x F.subtypeₗᵢ ∧
        S = axisImage E x F := by
  let q := R.orbit h x
  constructor
  · intro hS
    obtain ⟨F,hf,he⟩ := q.all_maximal.mp hS
    refine ⟨F,⟨(R.axes_iff h x F).mpr hf,he.trans (R.image_eq h x F).symm⟩,?_⟩
    rintro G ⟨hg,hg'⟩
    have hk : range (q.chart F) = range (q.chart G) :=
      he.symm.trans (hg'.trans (R.image_eq h x G))
    exact le_antisymm (q.chart_inclusion hf hk.ge)
      (q.chart_inclusion ((R.axes_iff h x G).mp hg) hk.le)
  rintro ⟨F,⟨hf,he⟩,_⟩
  exact q.all_maximal.mpr ⟨F,(R.axes_iff h x F).mp hf,he.trans (R.image_eq h x F)⟩

end Reflections
end
end PolarHeat.Riemann
