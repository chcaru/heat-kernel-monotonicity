/-
Scale out the first mode. On the desired time interval the remaining
coefficients have a common geometric bound in terms of the Casimir.
-/
import SU4.Frequency
import SU4.Shell
import Mathlib.Analysis.Real.Pi.Bounds

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay

def q := Real.exp (-(3 / 8))
def amp (t : ℝ) := Real.exp (-(t-3/2)/4)

lemma q_bounds : 0.6872892787 < q ∧ q < 0.6872892788 := by
  have h := abs_le.mp (Real.exp_bound (x := -(3/8)) (by norm_num) (by decide : 0 < 12))
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  unfold q
  constructor <;> linarith

lemma q_pos : 0 < q := Real.exp_pos _
lemma q_top : q ≤ 1 := by linarith [q_bounds.2]
lemma amp_pos (t : ℝ) : 0 < amp t := Real.exp_pos _
lemma amp_top {t : ℝ} (ht : 3/2 ≤ t) : amp t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  linarith

lemma scaled (p : ℕ) (t : ℝ) :
    Real.exp (-t * (p/4)) = q^p * amp t^p := by
  rw [amp,q,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

lemma amp_15 (t : ℝ) : amp t^15 = Real.exp (-15*(t-3/2)/4) := by
  rw [amp,← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

namespace Label

def weight (d : Label) (t : ℝ) : ℝ := d.D * q^d.P * amp t^d.P
def term (d : Label) (t s : ℝ) := d.weight t * d.eval (value s)
def slope (d : Label) (t s : ℝ) := d.weight t * d.eval (rate s)

lemma term_eq (d : Label) (t s : ℝ) :
    d.term t s = CommonRay.mode t (turns s) d.m := by
  rw [term,weight,← d.re,CommonRay.mode,Weyl.summand,d.size,d.energy,scaled]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma term_diff (d : Label) (t s : ℝ) : HasDerivAt (d.term t) (d.slope t s) s :=
  (d.deriv s).const_mul _

lemma eval_abs (d : Label) (s : ℝ) :
    |d.eval (rate s)| ≤ d.D * (4.4*d.L) := by
  have hb (k : ℕ) (hk : k ≤ 11*d.L) : |rate s k| ≤ 4.4*d.L := by
    have h : (k:ℝ) ≤ 11*d.L := by exact_mod_cast hk
    rw [rate,abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ freqR k by unfold freqR; positivity)]
    calc
      _ ≤ freqR k * 1 := by
        exact mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by unfold freqR; positivity)
      _ ≤ _ := by
        rw [freqR]
        nlinarith [Real.pi_lt_d4]
  apply abs_le.mpr
  constructor
  · rw [← mul_neg,← const]
    exact d.mono (fun k h => (abs_le.mp (hb k h)).1)
  rw [← const]
  exact d.mono (fun k h => (abs_le.mp (hb k h)).2)

def major (d : Label) := d.D^2 * (4.4*d.L) * q^d.P

theorem slope_abs {t : ℝ} (ht : 3/2 ≤ t) (s : ℝ) (d : Label) (hd : 3 ≤ d.L) :
    |d.slope t s| ≤ d.major * amp t^15 := by
  have hm : 15 ≤ d.P := le_trans (by nlinarith) d.gap
  have ha := pow_le_pow_of_le_one (amp_pos t).le (amp_top ht) hm
  have hp := d.pos
  have hq := q_pos
  have hv := amp_pos t
  rw [slope,weight,abs_mul,abs_of_pos (by positivity : 0 < d.D * q^d.P * amp t^d.P)]
  calc
    _ ≤ d.D * q^d.P * amp t^15 * (d.D*(4.4*d.L)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) (d.eval_abs s)
        (abs_nonneg _) (by positivity)
    _ = _ := by rw [major]; ring

end Label

end
end HeatKernel.FirstFoot.Witness
