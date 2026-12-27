/-
Derivatives of a Fourier mode, and the errors of rational substitution
at s = 1. The frequency bound 22 is needed only for widths through two.
-/
import SU4.Angles

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


def accel (s : ℝ) (k : ℕ) := -freqR k^2 * Real.cos (freqR k*s)
def jerk (s : ℝ) (k : ℕ) := freqR k^3 * Real.sin (freqR k*s)

lemma rate_diff (s : ℝ) (k : ℕ) :
    HasDerivAt (fun y => rate y k) (accel s k) s := by
  unfold rate accel
  convert (((hasDerivAt_id' s).const_mul (freqR k)).sin.const_mul (-freqR k)) using 1 <;>
    first | rfl | ring

lemma accel_diff (s : ℝ) (k : ℕ) :
    HasDerivAt (fun y => accel y k) (jerk s k) s := by
  unfold accel jerk
  convert (((hasDerivAt_id' s).const_mul (freqR k)).cos.const_mul (-freqR k^2)) using 1 <;>
    first | rfl | ring

def w (k : ℕ) : ℝ := k*3.1415926535/8

lemma w_bounds (k : ℕ) (hk : k ≤ 22) :
    0 ≤ w k ∧ w k ≤ freqR k ∧ freqR k ≤ w k + 0.000000001 ∧ freqR k ≤ 9 := by
  have h : (k:ℝ) ≤ 22 := by exact_mod_cast hk
  have hl := mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (Nat.cast_nonneg (α:=ℝ) k)
  have hu := mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (Nat.cast_nonneg (α:=ℝ) k)
  unfold w freqR
  refine ⟨by positivity,?_,?_,?_⟩ <;> linarith [Nat.cast_nonneg (α:=ℝ) k]

def wRate (k : ℕ) := -w k * sine k
def wAccel (k : ℕ) := -w k ^ 2 * sine (k+4)
def wJerk (k : ℕ) := (w k + 0.000000001) ^ 3

lemma estimate {x y u v a b c : ℝ} (hy : 0 ≤ y) (hz : y ≤ c)
    (h : |x-y| ≤ b) (hu : |u| ≤ 1) (hd : |u-v| ≤ a) :
    |-x*u - -y*v| ≤ b + c*a := by
  calc
    _ = |(x-y)*u+y*(u-v)| := by rw [← abs_neg]; congr 1; ring
    _ ≤ |(x-y)*u| + |y*(u-v)| := abs_add_le _ _
    _ ≤ b*1+c*a := by
      rw [abs_mul,abs_mul,abs_of_nonneg hy]
      exact add_le_add (mul_le_mul h hu (abs_nonneg _) ((abs_nonneg _).trans h))
        (mul_le_mul hz hd (abs_nonneg _) (hy.trans hz))
    _ = _ := by ring

lemma e_rate {k : ℕ} (hk : k ≤ 22) : |rate 1 k - wRate k| ≤ 0.0000001 := by
  obtain ⟨hw,hl,hu,hv⟩ := w_bounds k hk
  rw [rate,wRate,mul_one]
  have h : |freqR k - w k| ≤ 0.000000001 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  exact (estimate hw (hl.trans hv) h (abs_sin_le_one _) (oct k).1).trans (by norm_num)

lemma e_accel {k : ℕ} (hk : k ≤ 22) : |accel 1 k - wAccel k| ≤ 0.000001 := by
  obtain ⟨hw,hl,hu,hv⟩ := w_bounds k hk
  rw [accel,wAccel,mul_one]
  have h : |freqR k^2 - w k^2| ≤ 0.000000018 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by gcongr))]
    have h : freqR k + w k ≤ 18 := by linarith
    have h' : freqR k - w k ≤ 0.000000001 := by linarith
    linarith only [mul_le_mul h h' (sub_nonneg.mpr hl) (by norm_num)]
  have hw2 : w k^2 ≤ 81 := by nlinarith
  exact (estimate (sq_nonneg _) hw2 h (abs_cos_le_one _) (oct k).2).trans (by norm_num)

lemma e_jerk (s : ℝ) {k : ℕ} (hk : k ≤ 22) : |jerk s k| ≤ wJerk k := by
  obtain ⟨hw,hl,hu,_⟩ := w_bounds k hk
  have h := hw.trans hl
  rw [jerk,wJerk,abs_mul,abs_of_nonneg (by positivity : 0 ≤ freqR k ^ 3)]
  simpa using mul_le_mul (pow_le_pow_left₀ h hu 3) (abs_sin_le_one (freqR k*s))
    (abs_nonneg _) (by positivity)

end
end HeatKernel.FirstFoot.Witness
