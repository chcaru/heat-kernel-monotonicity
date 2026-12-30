/-
A smooth equal-dimensional germ preserving chart distances gives the metric pullback used in the Laplacian.
-/
import PolarHeat.LocalMetricEquality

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

set_option maxHeartbeats 650000 in
lemma pull (ha : P b ∈ (chartAt E x).target) (hb : b ∈ (chartAt F y).target)
    (hr : Module.finrank ℝ E = Module.finrank ℝ F)
    (hd : ContDiffAt ℝ 2 P b)
    (he : ∀ᶠ u in 𝓝 b, ∀ᶠ z in 𝓝 u,
      dist ((chartAt E x).symm (P u)) ((chartAt E x).symm (P z)) =
      dist ((chartAt F y).symm u) ((chartAt F y).symm z)) :
    Pull (chartForm y) (chartForm x) P b := by
  have hu := (chartAt F y).open_target.mem_nhds hb
  have hv := (chartAt E x).open_target.mem_nhds ha
  have hm : ∀ᶠ u in 𝓝 b, ∀ v w,
      chartForm x (P u) (fderiv ℝ P u v) (fderiv ℝ P u w) = chartForm y u v w := by
    filter_upwards [hu,hd.continuousAt hv,hd.eventually (by simp),he] with a h₁ h₂ h₃ h₄
    exact metric_equal h₂ h₁ (h₃.differentiableAt (by decide)) h₄
  refine ⟨((chartForm_smooth y).contDiffAt hu).differentiableAt (by simp),
    ((chartForm_smooth x).contDiffAt hv).differentiableAt (by simp),
    hd,?_,positive_chart ha,hm⟩
  have hi : Function.Injective (fderiv ℝ P b) := by
    intro v w h
    have hh := hm.self_of_nhds (v-w) (v-w)
    rw [map_sub,h,sub_self,map_zero] at hh
    exact sub_eq_zero.mp (Classical.byContradiction fun hne => (positive_chart hb).pos _ hne |>.ne hh)
  exact (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ P b).toLinearMap hi hr.symm).surjective

end Fibre
end
end PolarHeat.Riemann
