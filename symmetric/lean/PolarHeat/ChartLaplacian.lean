/-
Transfer the intrinsic Laplacian to any chart containing the given point.
-/
import PolarHeat.SmoothScalar
import PolarHeat.LaplacianIsometry
import PolarHeat.SmoothContraction

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Change
set_option maxHeartbeats 500000 in
theorem Twice.chart_laplace (h : Twice E f) (hz : z ∈ (chartAt E p).target) :
    laplacian E f ((chartAt E p).symm z) = delta (chartForm p) (inChart E f p) z := by
  let y := (chartAt E p).symm z
  let T := transition E E (IsometryEquiv.refl X) p y
  have hi : z ∈ T.source := in_overlap.mpr ⟨hz,mem_chart_source E y⟩
  have ey : T z = chartAt E y y := rfl
  have hc : Pull (chartForm p) (chartForm y) T z := by
    refine ⟨?_,?_,(regular hi).of_le (by decide),(bijective hi).2,?_,?_⟩
    · exact ((chartForm_smooth p).contDiffAt ((chartAt E p).open_target.mem_nhds hz)).differentiableAt
        (by simp)
    · exact tensor_at E y
    · exact positive_chart ((chartAt E y).map_source (mem_chart_source E _))
    filter_upwards [T.open_source.mem_nhds hi] with w hw using pullback hw
  let D := fderiv ℝ T z
  have hd : D.IsInvertible := by
    exact ⟨(LinearEquiv.ofBijective D.toLinearMap (bijective hi)).toContinuousLinearEquiv,rfl⟩
  have hb := frame_resolves E y
  have ha : Resolves (chartForm p z) (D.inverse ∘ frame E y) := by
    apply hb.comp
    · exact hd.inverse.surjective
    intro v w
    rw [← hc.metric.self_of_nhds]
    have hr (u) : D (D.inverse u) = u := DFunLike.congr_fun hd.self_comp_inverse u
    rw [hr,hr]
    rfl
  have he : inChart E f p =ᶠ[𝓝 z] inChart E f y ∘ T := by
    filter_upwards [T.open_source.mem_nhds hi] with a ha using congrArg f (image_eq ha).symm
  rw [delta_congr _ he,ha.delta (positive_chart hz),trace_at]
  exact (hc.trace ha hb (h y)).symm
end
end PolarHeat.Riemann
