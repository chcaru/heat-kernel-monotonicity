/-
The covering pulls back the positive forms in a whole chart neighborhood, which gives equality of Laplace traces.
-/
import PolarHeat.CoverChartDerivative
import PolarHeat.LaplacianIsometry

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Geometry Change Set
namespace RiemannianCover

variable {p : X → Y} (c : RiemannianCover F E p) {x : X} {y : Y} {z : E}

include c

omit c [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)] in
lemma at_center (x : X) : chartAt E x x ∈ overlap E F p x (p x) := by
  refine ⟨(chartAt E x).map_source (mem_chart_source E x),?_⟩
  rw [Set.mem_preimage,Function.comp_apply,(chartAt E x).left_inv (mem_chart_source E x)]
  exact mem_chart_source _ _

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)] in
theorem full (hz : z ∈ overlap E F p x y) :
    Function.Surjective (fderiv ℝ (coordinates E F p x y) z) := by
  let A := (fderiv ℝ (coordinates E F p x y) z).toLinearMap
  change Function.Surjective A
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (c.rank x)).mp
  intro v w he
  have h₁ : fderiv ℝ (coordinates E F p x y) z (v-w) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact he
  by_contra hn
  have hp := (positive_chart hz.1).pos (v-w) (sub_ne_zero.mpr hn)
  rw [c.maps_metric hz,h₁,map_zero] at hp
  exact lt_irrefl _ hp

theorem metric_pull (x : X) :
    Pull (chartForm x) (chartForm (p x)) (coordinates E F p x (p x)) (chartAt E x x) := by
  have hz := at_center (p:=p) (E:=E) (F:=F) x
  refine ⟨tensor_at E x,?_,(c.regular_chart hz).of_le (by decide),c.full hz,?_,?_⟩
  · rw [center]
    exact tensor_at F _
  · rw [center]
    exact positive_chart ((chartAt F (p x)).map_source (mem_chart_source F _))
  · filter_upwards [(c.domain x (p x)).mem_nhds hz] with w hw using fun a b => (c.maps_metric hw a b).symm

end RiemannianCover
end
end PolarHeat.Riemann
