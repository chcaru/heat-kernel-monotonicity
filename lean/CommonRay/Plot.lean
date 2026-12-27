/-
Two derivatives of the same smooth family. The first coordinate
moves the endpoint along the central edge. The second travels out
from the identity to that endpoint.
-/
import CommonRay.Values
import FirstFoot.GeometricAngles
import FirstFoot.RadialInterval

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
variable {a : ℝ}
open Radial

def trial (d : ℕ) (a : ℝ) (q : Time) (y s : ℝ) : ℝ :=
  flat (n := d+2) (by omega) a q (s • lift d y)

def plot (d : ℕ) (a : ℝ) (x : ℝ × ℝ) : Space (d+2) :=
  (a,point (x.2 • lift d x.1))

def rate (d : ℕ) (a : ℝ) (e : ℝ × ℝ) (q : Time) (x : ℝ × ℝ) :=
  (linear (by omega) q (plot d a x) (fderiv ℝ (plot d a) x e)).re

theorem lift_smooth (d : ℕ) : ContDiff ℝ 2 (lift d) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases
  · simp only [lift,Fin.cons_zero,Radial.center]
    fun_prop
  next i =>
    cases i using Fin.cases <;> simp only [lift,Fin.cons_zero,Fin.cons_succ,Radial.center] <;> fun_prop

theorem plot_smooth (d : ℕ) (a : ℝ) : ContDiff ℝ 2 (plot d a) :=
  contDiff_const.prodMk (Geometric.point_smooth.comp
    (contDiff_snd.smul ((lift_smooth d).comp contDiff_fst)))

theorem rate_cont (d : ℕ) (ha : 0 < a) (e : ℝ × ℝ) :
    Continuous fun z : Time × ℝ × ℝ => rate d a e z.1 z.2 := by
  have hF : Continuous fun z : Time × ℝ × ℝ =>
      linear (by omega) z.1 (plot d a z.2) := by
    have hc : Continuous fun z : Time × ℝ × ℝ => (z.1,plot d a z.2) :=
      continuous_fst.prodMk ((plot_smooth d a).continuous.comp continuous_snd)
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ContinuousAt.comp (f := fun w : Time × ℝ × ℝ => (w.1,plot d a w.2))
      (linear_cont (by omega) z.1 (plot d a z.2) ha) hc.continuousAt
  have hd : Continuous fun z : Time × ℝ × ℝ => fderiv ℝ (plot d a) z.2 e :=
    (((plot_smooth d a).continuous_fderiv (by norm_num)).comp continuous_snd).clm_apply
      continuous_const
  exact Complex.continuous_re.comp (hF.clm_apply hd)

theorem directional (d : ℕ) (ha : 0 < a) (q : Time) {c : ℝ → ℝ × ℝ}
    {e : ℝ × ℝ} {r : ℝ} (hc : HasDerivAt c e r) :
    HasDerivAt (fun s => trial d a q (c s).1 (c s).2) (rate d a e q (c r)) r := by
  have hp := ((plot_smooth d a).differentiable (by norm_num) (c r)).hasFDerivAt.comp_hasDerivAt r hc
  have hf := (family_deriv (by omega) q (plot d a (c r)) ha).restrictScalars ℝ
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hf.comp_hasDerivAt r hp)
  exact hd.sub_const (family (n := d+2) (by omega) q (a,point 0)).re

def edge (d : ℕ) (a : ℝ) (q : Time) (y : ℝ) := rate d a (1,0) q (y,1)

def radial (d : ℕ) (a : ℝ) (q : Time) (y r : ℝ) := rate d a (0,1) q (y,r)

theorem edge_cont (d : ℕ) (ha : 0 < a) : Continuous fun z : Time × ℝ => edge d a z.1 z.2 :=
  Continuous.comp (f := fun z : Time × ℝ => (z.1,z.2,(1:ℝ))) (rate_cont d ha (1,0))
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

theorem radial_cont (d : ℕ) (ha : 0 < a) (y : ℝ) :
    Continuous fun z : Time × ℝ => radial d a z.1 y z.2 :=
  Continuous.comp (f := fun z : Time × ℝ => (z.1,y,z.2)) (rate_cont d ha (0,1))
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

theorem edge_deriv (d : ℕ) (ha : 0 < a) (q : Time) (y : ℝ) :
    HasDerivAt (fun v => trial d a q v 1) (edge d a q y) y :=
  directional d ha q (r := y) (c := fun x => (x,1)) ((hasDerivAt_id' y).prodMk (hasDerivAt_const y (1:ℝ)))

theorem radial_deriv (d : ℕ) (ha : 0 < a) (q : Time) (y r : ℝ) :
    HasDerivAt (trial d a q y) (radial d a q y r) r :=
  directional d ha q (r := r) (c := fun x => (y,x)) ((hasDerivAt_const r y).prodMk (hasDerivAt_id' r))

end
end HeatKernel.FirstFoot.CommonRay
