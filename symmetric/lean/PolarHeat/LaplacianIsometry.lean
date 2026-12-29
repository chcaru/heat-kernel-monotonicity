/-
Surjective distance isometries preserve twice differentiability and commute with the Laplace operator.
-/
import PolarHeat.LaplacianTrace
import PolarHeat.IsometryPullback

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

namespace Change
variable (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
    {X Y : Type} [MetricSpace X] [MetricSpace Y] [ChartedSpace E X] [ChartedSpace F Y]


variable (e : X ≃ᵢ Y) (x : X)

lemma charts (f : Y → ℝ) : inChart E (f ∘ e) x =ᶠ[𝓝 (chartAt E x x)]
    (inChart F f (e x)) ∘ coord E F e x := by
  filter_upwards [lift E F e x] with t ht using congrArg f ht.symm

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


lemma pulls :
    Pull (chartForm x) (chartForm (e x)) (coord E F e x) (chartAt E x x) := by
  have hz := center_in (E := E) (F := F) e x
  refine ⟨tensor_at E x,?_,(smooth E F e x).of_le (by decide),(bijective hz).2,?_,?_⟩
  · rw [center]
    exact tensor_at F _
  · rw [center]
    exact positive_chart ((chartAt F (e x)).map_source (mem_chart_source F _))
  · filter_upwards [(transition E F e x (e x)).open_source.mem_nhds hz] with t ht
    exact pullback ht

variable {f : Y → ℝ}

theorem twice (hf : Twice F f) : Twice E (f ∘ e) := by
  intro y
  have hr := hf (e y)
  rw [← center E F e y] at hr
  exact (hr.comp _ ((smooth E F e y).of_le (by decide))).congr_of_eventuallyEq (charts E F e y f)

theorem laplace (hf : Twice F f) : laplacian E (f ∘ e) x = laplacian F f (e x) := by
  have hb := frame_resolves F (e x)
  have hr := hf (e x)
  rw [← center E F e x] at hb hr
  have ht := (pulls E F e x).trace (frame_resolves E x) hb hr
  rw [center] at ht
  rw [trace_at,trace_at,← ht]
  have he := charts E F e x f
  have he' := he.fderiv (𝕜 := ℝ)
  simp only [hess,he'.fderiv_eq,he.fderiv_eq]

end Change

end
end PolarHeat.Riemann
