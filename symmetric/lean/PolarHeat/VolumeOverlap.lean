/-
Metric volume patches agree on all Borel subsets of overlaps transported by isometries.
-/
import PolarHeat.ChartJacobian
import PolarHeat.VolumePatch

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]


variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]


namespace Change

variable {y : Y} {e : X ≃ᵢ Y} {z : E}

open Volume

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem on_patch (e : X ≃ᵢ Y) {s : Set X} (hm : MeasurableSet s)
    (hx : s ⊆ (chartAt E x).source) (hy : e '' s ⊆ (chartAt F y).source) :
    patch F y (e '' s) = patch E x s := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI := borel F
  letI : BorelSpace F := ⟨rfl⟩
  let P := transition E F e x y
  have hi : chartAt E x '' s ⊆ P.source := by
    rintro _ ⟨q,hq,rfl⟩
    rw [in_overlap,(chartAt E x).left_inv (hx hq)]
    exact ⟨(chartAt E x).map_source (hx hq),hy ⟨q,hq,rfl⟩⟩
  have he : P '' (chartAt E x '' s) = chartAt F y '' (e '' s) := by
    rw [Set.image_image,Set.image_image]
    apply Set.EqOn.image_eq
    intro q hq
    change chartAt F y (e ((chartAt E x).symm (chartAt E x q))) = _
    rw [(chartAt E x).left_inv (hx hq)]
  have hm' : MeasurableSet (e '' s) := e.toHomeomorph.measurableEmbedding.measurableSet_image' hm
  rw [patch_apply F hm' hy,
    patch_apply E hm hx,← he]
  exact jacobian (measurable_image hm hx) hi

end Change

end
end PolarHeat.Riemann
