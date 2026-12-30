/-
The exponential is distance nonincreasing by the metric speed bound along affine lines.
-/
import PolarHeat.OrbitMetricSpeed
import PolarHeat.JacobiEquality
import PolarHeat.MetricSpeedIntegral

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

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {v w : T} {y : F}

namespace Normal
variable {q} (d : q.Normal)
open Set

theorem speed_le (v w : T) : ‖d.velocityMap v w‖ ≤ ‖w‖ := by
  obtain ⟨B,hv,hb⟩ := M.flat_through v
  letI := @Fintype.ofFinite (M.Root B) (M.root_finite hb)
  let a : B := ⟨v,hv⟩
  exact (congrArg norm (d.velocity_flat hb a w)).trans_le (M.jacobi_le hb a w)

theorem speed_equal (he : ‖d.velocityMap v w‖ = ‖w‖) : Commute (M.P v) (M.P w) := by
  obtain ⟨B,hv,hb⟩ := M.flat_through v
  letI := @Fintype.ofFinite (M.Root B) (M.root_finite hb)
  let a : B := ⟨v,hv⟩
  exact M.jacobi_preserved hb a w ((congrArg norm (d.velocity_flat hb a w)).symm.trans he)

variable [CompactSpace X]

omit [FiniteDimensional ℝ T] in
theorem chord_limit (v w : T) (t : ℝ) :
    Tendsto (fun r => dist (q.exp (v+t • w)) (q.exp (v+(t+r) • w))^2 / r^2)
      (𝓝[≠] 0) (𝓝 (‖d.velocityMap (v+t • w) w‖^2)) := by
  have ha : HasDerivAt (fun r : ℝ => v + (t+r) • w) w 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add t).smul_const w).const_add v
  simpa only [add_zero] using d.velocity_limit ha

include d in
theorem chord_le (v w : T) : dist (q.exp v) (q.exp (v+w)) ≤ ‖w‖ := by
  let c := fun t : ℝ => q.exp (v+t • w)
  have hc : Continuous c := q.exp_cont.comp (by fun_prop)
  let B := fun t : ℝ => t * ‖w‖
  have hB : Continuous B := by unfold B;fun_prop
  have hb (t : ℝ) : HasDerivAt B ‖w‖ t := by
    simpa [B] using (hasDerivAt_id' t).mul_const ‖w‖
  have H : dist (c 0) (c 1) ≤ B 1 :=
    image_le_of_liminf_slope_right_le_deriv_boundary
      (continuous_const.dist hc).continuousOn (by simp [B]) hB.continuousOn
      (fun t _ => (hb t).hasDerivWithinAt)
      (fun t _ r hr => Riemann.speed_slope (v := fun s => ‖d.velocityMap (v+s • w) w‖) (c 0) t r
        (lt_of_le_of_lt (d.speed_le _ w) hr) (norm_nonneg _) (d.chord_limit v w t))
      (right_mem_Icc.mpr zero_le_one)
  simpa [B,c] using H

end Normal
end Orbit
end SymmetricPair
end
end PolarHeat
