/-
An isometry of chart distances pulls the metric back, by speed comparison and polarization.
-/
import PolarHeat.LocalMetricSpeed
import PolarHeat.ChartLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {x : X} {a : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Metric
namespace Fibre

variable {y : Y} {b : F} {p : X → Y} {q : Y → X}
variable {P : F → E}

set_option maxHeartbeats 600000 in
lemma metric_equal (ha : P b ∈ (chartAt E x).target) (hb : b ∈ (chartAt F y).target)
    (hd : DifferentiableAt ℝ P b)
    (he : ∀ᶠ z in 𝓝 b, dist ((chartAt E x).symm (P b)) ((chartAt E x).symm (P z)) =
      dist ((chartAt F y).symm b) ((chartAt F y).symm z)) (v w : F) :
    chartForm x (P b) (fderiv ℝ P b v) (fderiv ℝ P b w) = chartForm y b v w := by
  have hh (u : F) :
      chartForm x (P b) (fderiv ℝ P b u) (fderiv ℝ P b u) = chartForm y b u u := by
    have hu := metric_speed (P := id) hb (differentiableAt_id) u
    rw [fderiv_id] at hu
    refine tendsto_nhds_unique (metric_speed ha hd u) (hu.congr' ?_)
    have ht : Tendsto (fun t : ℝ => b + t • u) (𝓝[≠] 0) (𝓝 b) := by
      simpa using ((show Continuous (fun t : ℝ => b + t • u) by
        fun_prop).continuousAt (x := 0)).continuousWithinAt (s := {0}ᶜ) |>.tendsto
    filter_upwards [ht.eventually he] with t h
    rw [h]
    rfl
  have h := hh (v+w)
  simp only [map_add,_root_.add_apply,hh,(positive_chart ha).symm (fderiv ℝ P b w),
    (positive_chart hb).symm w] at h
  linarith

end Fibre
end
end PolarHeat.Riemann
