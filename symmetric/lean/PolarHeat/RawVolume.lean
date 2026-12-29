/-
Construction of Riemannian volume by compatibility and compact gluing.
-/
import PolarHeat.VolumeOverlap
import PolarHeat.VolumeGlue

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open scoped ENNReal
namespace Volume

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X]

/-- Volume before normalization, agreeing with the metric density on every chart. -/
def Raw (μ : Measure X) : Prop :=
  ∀ x (s : Set X), MeasurableSet s → s ⊆ (chartAt E x).source → μ s = patch E x s

variable [CompactSpace X]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [RiemannianBundle (fun x => TangentSpace 𝓘(ℝ,E) (x : X))]
    [MeasurableSpace X] [BorelSpace X] in
lemma cover : ∃ f : Finset X, Set.univ ⊆ ⋃ x ∈ f, (chartAt E x).source :=
  isCompact_univ.elim_finite_subcover (fun x => (chartAt E x).source)
    (fun x => (chartAt E x).open_source) (fun x _ => Set.mem_iUnion.mpr ⟨x,mem_chart_source E x⟩)

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (X)

theorem raw_exists :
    ∃ μ : Measure X, Raw E μ := by
  obtain ⟨f,hf⟩ := cover (X := X) E
  refine glue (patch E) (fun i => (chartAt E i).open_source.measurableSet) ?_ f hf
  intro i j s hm hi hj
  have he : IsometryEquiv.refl X '' s = s := Set.image_id _
  have ht : IsometryEquiv.refl X '' s ⊆ (chartAt E i).source := he.symm ▸ hi
  have h := Change.on_patch (IsometryEquiv.refl X) hm hj ht
  rwa [he] at h

end Volume

end
end PolarHeat.Riemann
