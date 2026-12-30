/-
Pair the velocity of the local logarithm of a translated geodesic with fixed directions.
-/
import PolarHeat.ShortComposition
import PolarHeat.RelativeIsotropy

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

variable {q} (d : q.Normal) {a b c w : T} {t : ℝ} [FiniteDimensional ℝ T]

def curve (a b : T) (t : ℝ) := d.mix a (t • b)

omit [FiniteDimensional ℝ T] in
theorem moving (h : ‖a‖ + ‖t • b‖ < d.r) :
    HasDerivAt (d.curve a b) (deriv (d.curve a b) t) t ∧
    fderiv ℝ M.point (d.curve a b t) (deriv (d.curve a b) t) =
      (M.travel a * M.travel (t • b)) (M.P b M.o) := by
  have hg : HasDerivAt (fun s : ℝ => M.point (s • b))
      (M.travel (t • b) (M.P b M.o)) t := by
    simp only [point,M.travel_smul]
    simpa only [mul_apply_eq_comp,_root_.zero_apply,map_zero,add_zero,zero_add]
      using (MatrixFlow.tangent (M.P b) t).clm_apply (hasDerivAt_const t M.o)
  have hi := (M.travel a).hasFDerivAt.comp_hasDerivAt t hg
  have hf : HasDerivAt (d.curve a b) (deriv (d.curve a b) t) t :=
    (((d.mixed h).2.2.2.differentiableAt (by simp)).comp t hi.differentiableAt).hasDerivAt
  refine ⟨hf,?_⟩
  apply ((M.smooth_point.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hf).unique
  apply hi.congr_of_eventuallyEq
  have hc : Continuous (fun s : ℝ => ‖a‖ + ‖s • b‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with s hs
  exact (d.mixed hs).1

theorem velocity (h : ‖a‖ + ‖t • b‖ < d.r)
    (ha : Commute (M.P a) (M.P w)) (hb : Commute (M.P b) (M.P w))
    (hc : Commute (M.P (d.curve a b t)) (M.P w)) :
    ⟪w,deriv (d.curve a b) t⟫ = ⟪w,b⟫ := by
  have he : M.point (d.curve a b t) = M.travel a (M.point (t • b)) := (d.mixed h).1
  have hu := M.relative_K he
  have hw := M.relative_fix he ha (by rw [map_smul];exact hb.smul_left t) hc
  refine (M.tangent_inner hc (b := M.action (star (M.travel (d.curve a b t)) * (M.travel a * M.travel (t • b))) b) ?_).trans ?_
  · rw [(d.moving h).2,M.P_action hu]
    simp only [mul_apply_eq_comp,(M.K_inv hu).2]
    conv => rhs; rw [← mul_apply_eq_comp,(M.unitary (M.travel_mem _)).1]
    rfl
  · exact (congrArg (fun u => ⟪u,M.action (star (M.travel (d.curve a b t)) * (M.travel a * M.travel (t • b))) b⟫) hw.symm).trans (M.action_inner hu w b)

end Normal

end Orbit
end SymmetricPair
end
end PolarHeat
