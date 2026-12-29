/-
Coordinate changes through distance isometries are smooth on every chart overlap.
-/
import PolarHeat.IsometryDifferential

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

namespace Change
variable (E F : Type) [TopologicalSpace E] [TopologicalSpace F]
    {X Y : Type} [MetricSpace X] [MetricSpace Y] [ChartedSpace E X] [ChartedSpace F Y]


def transition (e : X ≃ᵢ Y) (x : X) (y : Y) : OpenPartialHomeomorph E F :=
  (chartAt E x).symm.trans (e.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt F y))

variable {E F} {x : X} {y : Y} {e : X ≃ᵢ Y} {z : E}

lemma in_overlap : z ∈ (transition E F e x y).source ↔
    z ∈ (chartAt E x).target ∧ e ((chartAt E x).symm z) ∈ (chartAt F y).source := by
  change _ ∧ (_ ∈ Set.univ ∧ _) ↔ _
  simp only [Set.mem_univ,true_and]
  rfl

lemma image_eq (hz : z ∈ (transition E F e x y).source) :
    (chartAt F y).symm (transition E F e x y z) = e ((chartAt E x).symm z) :=
  (chartAt F y).left_inv (in_overlap.mp hz).2

lemma inverse_apply (w : F) :
    (transition E F e x y).symm w = transition F E e.symm y x w := rfl

lemma center_in (e : X ≃ᵢ Y) (x : X) :
    chartAt E x x ∈ (transition E F e x (e x)).source := by
  have h := mem_chart_source E x
  rw [in_overlap,(chartAt E x).left_inv h]
  exact ⟨(chartAt E x).map_source h,mem_chart_source F _⟩

end Change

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

lemma regular (hz : z ∈ (transition E F e x y).source) :
    ContDiffAt ℝ ∞ (transition E F e x y) z := by
  obtain ⟨h1,h2⟩ := in_overlap.mp hz
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm z :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds h1)
  have ht : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F y) (e ((chartAt E x).symm z)) :=
    contMDiffOn_chart.contMDiffAt ((chartAt F y).open_source.mem_nhds h2)
  exact contMDiffAt_iff_contDiffAt.mp
    (ht.comp (f := e ∘ (chartAt E x).symm) z (((isometry_smooth (E := E) (F := F) e) _).comp z hs))

end Change

end
end PolarHeat.Riemann
