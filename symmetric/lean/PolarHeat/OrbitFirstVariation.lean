/-
The differential of squared distance to a short radial endpoint at the pole.
-/
import PolarHeat.ShortVelocity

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

theorem square_variation (hv : ‖v‖ < d.r) (w : T) :
    HasDerivAt (fun t : ℝ => dist (q.exp v) (q.exp (t • w)) ^ 2) (-2 * ⟪v,w⟫) 0 := by
  have hz : ‖-v‖ + ‖(0:ℝ) • w‖ < d.r := by simpa
  have he : d.curve (-v) w 0 = -v := by
    rw [curve,mix,zero_smul,M.point_zero]
    exact (d.near _ (by rwa [norm_neg] : ‖-v‖ < d.r)).2.1
  obtain ⟨ha,hb⟩ := d.moving hz
  rw [he,zero_smul,M.travel_zero,mul_one] at hb
  have hm := M.tangent_inner (Commute.refl (M.P (-v))) hb
  have hd := ha.norm_sq
  rw [he,hm,inner_neg_left,mul_neg,← neg_mul] at hd
  refine hd.congr_of_eventuallyEq ?_
  have hc : Continuous (fun t : ℝ => ‖-v‖+‖t • w‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hz)] with t ht
  rw [curve,(d.mixed ht).2.1,neg_neg]

end Normal
end Orbit
end SymmetricPair
end
end PolarHeat
