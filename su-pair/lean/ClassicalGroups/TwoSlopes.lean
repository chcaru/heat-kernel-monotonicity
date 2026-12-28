/-
An upper secant for the next site, and exact cancellation of the constant part of the covariance.
-/
import ClassicalGroups.ResponseBounds

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def share (n : ℕ) := (1-1/(n:ℝ)^2)/2
def debit (n : ℕ) (t : ℝ) := share n * (opposite (n-1) t-1)
def credit (n : ℕ) (t : ℝ) := share n * (opposite (n+1) t-1)

theorem payment_eq (hn : 2 ≤ n) (t : ℝ) :
    pressure n t = fraction n t*(credit n t-debit n t) := by
  have hi : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < n := by omega
  have hh : 0 < (n:ℝ)-1 := by linarith
  rw [pressure,bump,credit,debit,opposite,opposite,share,Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_succ,Nat.cast_one]
  field_simp
  ring

theorem share_nonneg (hn : 2 ≤ n) : 0 ≤ share n := by
  have hi : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < n := by omega
  rw [share];field_simp;nlinarith

theorem forward_high (hn : 0 < n) (ht : 0 < t) {u : ℝ} (hp : 1 < u)
    (he : u ≤ rate n t) : opposite n t - 1 ≤ u/(u-1) := by
  have hh := secant_up hn ht
  have hd := secant_down hn ht
  have hg := mul_le_mul_of_nonneg_right he (gap_range hn ht).1.le
  have hf := fraction_pos hn ht
  have hu : u-1 ≤ ratio n t*u := by
    unfold gap at *
    linarith only [hd,hg,hf]
  apply le_of_mul_le_mul_left _ (ratio_pos n ht)
  rw [← mul_div_assoc]
  exact (hh.trans (hd.trans (by linarith : 1-fraction n t ≤ 1))).trans
    ((one_le_div (by linarith : 0 < u-1)).mpr hu)

theorem forward_normal (hn : 0 < n) (ht : 0 < t) (hu : 5.5 ≤ n*t) :
    opposite n t - 1 ≤ 0.52*(n*t)-1 := by
  have hh := translated hn ht hu
  unfold Translated at hh
  rw [opposite,sub_le_sub_iff_right,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh ht.le]
end
end HeatKernel.FirstFoot.Ensemble
