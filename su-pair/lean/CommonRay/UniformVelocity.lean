/-
Take the derivative of a compactified difference on the group.
Uniform bounds at the first spectral rate apply to every translate
of a fixed direction.
-/
import CommonRay.UniformValue
import CommonRay.Rapid

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

variable {t a : ℝ} {X : Mat n}

def groupDiff (hn : 0 < n) (X : Mat n) (a : ℝ) (q : Time) (g : SU n) :=
  (linear hn q (a,g.val) ((0:ℂ),g.val*X)).re

theorem groupDiff_cont (hn : 0 < n) (ha : 0 < a) (X : Mat n) :
    Continuous fun z : Time × SU n => groupDiff hn X a z.1 z.2 := by
  have hc : Continuous (fun z : Time × SU n => (z.1,(a:ℂ),z.2.val)) :=
    continuous_fst.prodMk (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
  have hh : Continuous (fun z : Time × SU n => linear hn z.1 (a,z.2.val)) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact ContinuousAt.comp (f := fun z : Time × SU n => (z.1,(a:ℂ),z.2.val))
      (linear_cont hn z.1 (a,z.2.val) ha) hc.continuousAt
  exact Complex.continuous_re.comp (hh.clm_apply
    (continuous_const.prodMk ((continuous_subtype_val.comp continuous_snd).mul continuous_const)))

theorem groupDiff_deriv (hn : 0 < n) (ha : 0 < a) (q : Time) (hX : Tangent X) (g : SU n) :
    HasDerivAt (fun s => groupValue hn a q (g * ray X hX.path s)) (groupDiff hn X a q g) 0 := by
  have hv := (hasDerivAt_const (0:ℝ) (a:ℂ)).prodMk (trajectory_deriv g.val X 0)
  have hd := ((family_deriv hn q (a,trajectory g.val X 0) ha).restrictScalars ℝ).comp_hasDerivAt
    0 hv
  rw [trajectory_zero] at hd
  exact re_deriv hd

theorem groupDiff_eq (hn : 2 ≤ n) (ha : 0 < a) (hat : a ≤ t) (hX : Tangent X) (g : SU n) :
    let hp : 0 < n := by omega
    groupDiff hp X a (index hat) g = factor n a t * velocity hp X t g := by
  have hp : 0 < n := by omega
  have hh := (groupDiff_deriv hp ha (index hat) hX g).sub_const (groupValue hp a (index hat) 1)
  have hd := ((first hp (ha.trans_le hat) hX g 0).sub_const (density t (1:SU n))).const_mul
    (factor n a t)
  rw [ray_start,mul_one] at hd
  exact hh.unique (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun s => group_difference hn ha hat (g * ray X hX.path s)))

end
end HeatKernel.FirstFoot.CommonRay
