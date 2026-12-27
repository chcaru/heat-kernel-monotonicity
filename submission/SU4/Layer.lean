/-
The normalized spatial derivative, its spatial derivative and its v
derivative divided by v^4. Use the latter polynomial directly at v = 0.
-/
import SU4.Rates
import SU4.Series

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


namespace Label

variable (d : Label)

theorem upper : d.P ≤ 4*d.L*(d.L+4) := by
  unfold P L
  nlinarith

theorem late (h : 3 ≤ d.L) : 20 ≤ d.P := le_trans (by nlinarith) d.gap

theorem price : ((d.P - 15:ℕ):ℝ) ≤ 84 * factor d.L := by
  have he : ((d.P - 15:ℕ):ℝ) ≤ 4*(d.L:ℝ)*(d.L+4) := by
    exact_mod_cast (Nat.sub_le _ 15).trans d.upper
  unfold factor
  linarith

theorem second (s : ℝ) :
    HasDerivAt (fun z => d.eval (rate z)) (d.eval (accel s)) s := by
  unfold eval basis4 basis3 basis2
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun a _ =>
    HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun c _ => ?_
  exact rate_diff _ _

lemma accel_abs (s : ℝ) :
    |d.eval (accel s)| ≤ d.D * (4.4*d.L)^2 := by
  have hb (k : ℕ) (hk : k ≤ 11*d.L) : |accel s k| ≤ (4.4*d.L)^2 := by
    have h : (k:ℝ) ≤ 11*d.L := by exact_mod_cast hk
    have hx : 0 ≤ freqR k := by unfold freqR; positivity
    have hu : freqR k ≤ 4.4*d.L := by
      rw [freqR]
      nlinarith [Real.pi_lt_d4]
    rw [accel,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
    simpa using mul_le_mul (pow_le_pow_left₀ hx hu 2) (abs_cos_le_one (freqR k*s))
      (abs_nonneg _) (by positivity)
  apply abs_le.mpr
  constructor
  · rw [← mul_neg,← const]
    exact d.mono (fun k h => (abs_le.mp (hb k h)).1)
  rw [← const]
  exact d.mono (fun k h => (abs_le.mp (hb k h)).2)

def raw (v s : ℝ) := d.D * q^d.P * v^(d.P-15) * d.eval (rate s)
def bend (v s : ℝ) := d.D * q^d.P * v^(d.P-15) * d.eval (accel s)
def vary (v s : ℝ) := d.D * q^d.P * ((d.P-15:ℕ):ℝ) * v^(d.P-20) * d.eval (rate s)

lemma raw_eq (h : 3 ≤ d.L) (t s : ℝ) :
    d.slope t s = d.raw (amp t) s * amp t^15 := by
  have ha : amp t^d.P = amp t^(d.P-15)*amp t^15 := by
    rw [← pow_add,Nat.sub_add_cancel (le_trans (by decide) (d.late h))]
  rw [slope,weight,ha,raw]
  ring

lemma raw_space (v s : ℝ) : HasDerivAt (d.raw v) (d.bend v s) s :=
  (d.second s).const_mul _

lemma raw_param (h : 3 ≤ d.L) (v s : ℝ) :
    HasDerivAt (fun x => d.raw x s) (d.vary v s * v^4) v := by
  have h' := d.late h
  have e : v^((d.P-15)-1) = v^(d.P-20)*v^4 := by
    rw [← pow_add,show d.P-20+4 = d.P-15-1 by omega]
  have hz := (((hasDerivAt_id' v).pow (d.P-15)).const_mul (d.D * q^d.P)).mul_const
    (d.eval (rate s))
  exact hz.congr_deriv (by rw [e,vary]; ring)

lemma raw_cont : Continuous (fun x : ℝ × ℝ => d.raw x.1 x.2) := by
  have hh : Continuous fun s => d.eval (rate s) := continuous_iff_continuousAt.mpr
    (fun s => (d.second s).continuousAt)
  unfold raw
  exact (continuous_const.mul (continuous_fst.pow _)).mul (hh.comp continuous_snd)

lemma bend_cont : Continuous (fun x : ℝ × ℝ => d.bend x.1 x.2) := by
  have hh (s : ℝ) : HasDerivAt (fun z => d.eval (accel z)) (d.eval (jerk s)) s := by
    unfold eval basis4 basis3 basis2
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun a _ =>
      HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun c _ => ?_
    exact accel_diff _ _
  have hc := continuous_iff_continuousAt.mpr (fun s => (hh s).continuousAt)
  unfold bend
  exact (continuous_const.mul (continuous_fst.pow _)).mul (hc.comp continuous_snd)

end Label

end
end HeatKernel.FirstFoot.Witness
