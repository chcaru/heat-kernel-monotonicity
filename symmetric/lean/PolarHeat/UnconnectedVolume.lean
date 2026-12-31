/-
Construct normalized probability volume on every nonempty compact manifold with a smooth Riemannian tensor.
-/
import PolarHeat.VolumeAcrossCharts
import PolarHeat.VolumeNormalization

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]

open Geometry Change
namespace Components
variable {x y : X} {z : E}

open Volume
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem patch_compat {s : Set X} (hm : MeasurableSet s)
    (hx : s ⊆ (chartAt E x).source) (hy : s ⊆ (chartAt E y).source) :
    patch E y s = patch E x s := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let P := Levi.overlap E x y
  have hi : chartAt E x '' s ⊆ P.source := by
    rintro _ ⟨q,hq,rfl⟩
    rw [in_overlap,(chartAt E x).left_inv (hx hq)]
    exact ⟨(chartAt E x).map_source (hx hq),hy hq⟩
  have he : P '' (chartAt E x '' s) = chartAt E y '' s := by
    rw [Set.image_image]
    apply Set.EqOn.image_eq
    intro q hq
    change chartAt E y ((chartAt E x).symm (chartAt E x q)) = _
    rw [(chartAt E x).left_inv (hx hq)]
  rw [patch_apply E hm hy,patch_apply E hm hx,← he]
  exact overlap_jacobian (measurable_image hm hx) hi

variable [CompactSpace X]

variable (E X)

theorem raw : ∃ μ : Measure X, Raw E μ := by
  obtain ⟨f,hf⟩ := cover (X := X) E
  exact glue (patch E) (fun i => (chartAt E i).open_source.measurableSet)
    (fun _ _ _ hm hi hj => patch_compat hm hj hi) f hf

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem volume_exists [Nonempty X] : ∃ μ : Measure X, ProbabilityVolume E μ := by
  obtain ⟨μ,hμ⟩ := raw E X
  exact ⟨_,hμ.probability⟩

end Components
end
end PolarHeat.Riemann
