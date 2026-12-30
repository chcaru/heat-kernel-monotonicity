/-
Compute the actual metric speed by the logarithm translated to the initial point of the curve.
-/
import PolarHeat.OrbitVelocity
import PolarHeat.FactorLogarithms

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

theorem local_norm {v w : T} (hk : dist (q.exp v) (q.exp w) < d.r) :
    dist (q.exp v) (q.exp w) = ‖d.L (M.travel (-v) (M.point w))‖ := by
  obtain ⟨z,hz,hn⟩ := q.shortest (q.move (M.travel (-v)) (q.exp w))
  rw [← q.sep,neg_neg] at hn
  have he : M.point z = M.travel (-v) (M.point w) := by
    rw [← q.image,hz,q.action (M.travel_mem _),q.image]
  rw [← he,(d.near _ (hn.trans_lt hk)).2.1,hn]

theorem velocity_limit [CompactSpace X] {a : ℝ → T} {w : T} (ha : HasDerivAt a w 0) :
    Tendsto (fun t => dist (q.exp (a 0)) (q.exp (a t))^2 / t^2) (𝓝[≠] 0)
      (𝓝 (‖d.velocityMap (a 0) w‖^2)) := by
  let v := a 0
  let c := fun t => d.L (M.travel (-v) (M.point (a t)))
  have he : M.travel (-v) (M.point (a 0)) = M.o := by
    rw [M.travel_neg,point,← mul_apply_eq_comp,(M.unitary (M.travel_mem v)).2]
    rfl
  have hd : HasDerivAt c (d.velocityMap v w) 0 := by
    have h₁ := (M.smooth_point.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 ha
    have h₂ := (M.travel (-v)).hasFDerivAt.comp_hasDerivAt 0 h₁
    have h₃ : HasFDerivAt d.L (fderiv ℝ d.L M.o) (M.travel (-v) (M.point (a 0))) := by
      rw [he]
      exact (d.smooth_L.differentiableAt (by simp)).hasFDerivAt
    exact h₃.comp_hasDerivAt _ h₂
  have hz : c 0 = 0 := (congrArg d.L he).trans d.log_zero
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd).norm.pow 2
  have hg := q.exp_cont.continuousAt.comp ha.continuousAt
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), dist (q.exp (a 0)) (q.exp (a t)) < d.r :=
    (continuousAt_const.dist hg).eventually (gt_mem_nhds (by simpa using d.pos))
  refine h.congr' ?_
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds] with t ht
  rw [d.local_norm ht,zero_add,hz,sub_zero]
  change ‖t⁻¹ • c t‖^2 = ‖c t‖^2 / t^2
  rw [norm_smul,mul_pow,norm_inv,inv_pow,Real.norm_eq_abs,sq_abs,div_eq_mul_inv,mul_comm]

end Normal

end Orbit
end SymmetricPair
end
end PolarHeat
