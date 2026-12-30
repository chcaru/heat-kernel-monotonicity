/-
The logarithmic velocity in the translated frame is the Jacobi operator on each flat.
-/
import PolarHeat.ShortComposition
import PolarHeat.SincDifferential

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

namespace Normal
variable {q} (d : q.Normal)

theorem smooth_L : ContDiffAt ℝ ∞ d.L M.o := by
  rw [← M.point_zero]
  exact (d.near _ (by simpa using d.pos : ‖(0:T)‖ < d.r)).2.2

theorem log_zero : d.L M.o = 0 := by
  rw [← M.point_zero]
  exact (d.near _ (by simpa using d.pos : ‖(0:T)‖ < d.r)).2.1

theorem log_derivative (w : T) :
    fderiv ℝ d.L M.o (M.P w M.o) = w := by
  have he : d.L ∘ M.point =ᶠ[𝓝 (0:T)] id := by
    filter_upwards [Metric.ball_mem_nhds (0:T) d.pos] with v hv
    exact (d.near v (by rwa [Metric.mem_ball,dist_zero_right] at hv)).2.1
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rw [M.point_zero];exact d.smooth_L.differentiableAt (by simp))
    (M.smooth_point.differentiable (by simp) 0),M.point_zero,fderiv_id] at hd
  have hk := DFunLike.congr_fun hd w
  rw [ContinuousLinearMap.comp_apply,M.d_commuting (by simp),M.travel_zero] at hk
  exact hk

def velocityMap (v : T) : T →L[ℝ] T :=
  (fderiv ℝ d.L M.o).comp ((M.travel (-v)).comp (fderiv ℝ M.point v))

theorem velocity_smooth : ContDiff ℝ ∞ d.velocityMap := by
  have ht : ContDiff ℝ ∞ (fun v : T => M.travel (-v)) :=
    (MatrixFlow.smooth.comp M.P.contDiff).comp contDiff_neg
  exact contDiff_const.clm_comp (ht.clm_comp (M.smooth_point.fderiv_right (by simp)))

theorem velocity_zero (v : T) : d.velocityMap 0 v = v := by
  rw [velocityMap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,neg_zero,
    M.d_commuting (by simp),M.travel_zero]
  exact d.log_derivative v

theorem velocity_flat [FiniteDimensional ℝ T] [Fintype (M.Root F)] (v : F) (w : T) :
    d.velocityMap v w = M.jacobi h v w := by
  rw [velocityMap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    M.d_point h,M.travel_neg,← mul_apply_eq_comp,(M.unitary (M.travel_mem _)).2]
  exact d.log_derivative _

end Normal

end Orbit
end SymmetricPair
end
end PolarHeat
