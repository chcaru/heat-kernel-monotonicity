/-
Turn the radial Jacobi comparison into a uniform displacement bound on a regular orbit.
-/
import PolarHeat.RegularCenters

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
open JacobiFrame

namespace RadialMetric
variable (D : RadialMetric R T)

include D in
lemma local_speed {y : X} (e : X ≃ᵢ X) (he : e T.pole = T.pole)
    (hx : JacobiFrame.Regular R x) (hy : e (T.chart x) = y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0:V), dist (T.shift v (T.rev 0 y)) (T.rev 0 y) ≤ (1+ε)*‖v‖ := by
  have h0 := M.center _ _ T.mem
  let k := T.rev ((1/2:ℝ) • x) * e⁻¹
  have hk : k T.pole = T.chart x := by
    rw [show k T.pole = _ from IsometryEquiv.mul_apply ..,
      show e⁻¹ T.pole = T.pole from by simpa only [he] using e.inv_apply_self T.pole,← h0,T.reversed]
    congr 1;module
  have hj : k y = T.pole := by
    rw [← hy,show k _ = _ from IsometryEquiv.mul_apply ..,e.inv_apply_self,T.reversed,
      show (1/2:ℝ) • x + (1/2:ℝ) • x - x = 0 by module,h0]
  let F := fun v : V => k (T.chart ((1/2:ℝ) • v))
  have hF : Tendsto F (𝓝 0) (𝓝 (T.chart x)) := by
    have hc : Continuous F := k.continuous.comp (T.continuous.comp
      (continuous_const.smul continuous_id))
    simpa only [F,smul_zero,h0,hk] using hc.tendsto 0
  filter_upwards [hF.eventually (D.estimate hx (show 0 < 2*ε by positivity)),
    Metric.ball_mem_nhds (0:V) M.positive] with v hv hd
  have hu : ‖(1/2:ℝ) • v - 0‖ = 1/2*‖v‖ := by
    rw [sub_zero,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [mem_ball,dist_zero_right] at hd
  rw [← hk,← hj] at hv
  dsimp only [F] at hv
  rw [← Symmetries.equivariant M.joining,← Symmetries.equivariant M.joining,
    k.dist_eq,k.dist_eq,hj,← h0,
    M.small _ _ T.mem _ _ (by rw [hu];linarith [M.positive]),hu] at hv
  rw [Transvection.shift,IsometryEquiv.mul_apply,← IsometryEquiv.mul_apply (T.rev 0),T.rev_rev]
  rw [show (1+ε)*‖v‖ = (2+2*ε)*(1/2*‖v‖) by ring]
  exact hv

end RadialMetric
end
end PolarHeat
