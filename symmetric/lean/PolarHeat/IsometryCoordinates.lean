/-
Preferred coordinate representations of distance isometries.
-/
import PolarHeat.IsometrySmooth

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

namespace Change
variable (E F : Type) [TopologicalSpace E] [TopologicalSpace F]
    {X Y : Type} [MetricSpace X] [MetricSpace Y] [ChartedSpace E X] [ChartedSpace F Y]

def coord (e : X ≃ᵢ Y) (x : X) : E → F :=
  chartAt F (e x) ∘ e ∘ (chartAt E x).symm

variable (e : X ≃ᵢ Y) (x : X)

lemma center : coord E F e x (chartAt E x x) = chartAt F (e x) (e x) := by
  rw [coord,Function.comp_apply,Function.comp_apply,(chartAt E x).left_inv (mem_chart_source E x)]

lemma lift :
    ∀ᶠ z in 𝓝 (chartAt E x x),
      (chartAt F (e x)).symm (coord E F e x z) = e ((chartAt E x).symm z) := by
  have hs := mem_chart_source E x
  have ha := ((chartAt E x).symm.continuousAt ((chartAt E x).map_source hs)).tendsto
  rw [(chartAt E x).left_inv hs] at ha
  filter_upwards [((e.continuous.tendsto x).comp ha).eventually
    ((chartAt F (e x)).open_source.mem_nhds (mem_chart_source F _))] with z hz
  exact (chartAt F (e x)).left_inv hz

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

variable (E F) (e : X ≃ᵢ Y) (x : X)

lemma smooth : ContDiffAt ℝ ∞ (coord E F e x) (chartAt E x x) := by
  have h := (contMDiffAt_iff.mp (isometry_smooth (E := E) (F := F) e x)).2
  rw [modelWithCornersSelf_coe,Set.range_id,contDiffWithinAt_univ] at h
  exact h

lemma deriv : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) e x = fderiv ℝ (coord E F e x) (chartAt E x x) := by
  rw [mfderiv,if_pos ((isometry_smooth (E := E) (F := F) e x).mdifferentiableAt (by simp)),
    modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  rfl

end Change

end
end PolarHeat.Riemann
