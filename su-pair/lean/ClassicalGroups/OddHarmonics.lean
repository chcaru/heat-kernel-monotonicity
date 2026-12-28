/-
A relative two-point estimate valid without an upper bound on the Gaussian rate.
-/
import ClassicalGroups.RelativeHarmonics

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {q A D : ℝ}

theorem relative_joint (b : Fin n) (ht : 0 < t) (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6) :
    1-fraction n t + ratio n t*(opposite n t-1) ≤
      (2*rate n t + 20*rate n t*q^6)*gap n t := by
  let f := fun k => powerPair n t k - signK k*powerPair n t k - zig n t k
  have hz : f 1 = 0 ∧ f 2 = 0 := by norm_num [f,powerPair,zig,signK];ring
  have he (k : ℕ) (_ : 3 ≤ k) : f k ≤ 2*powerPair n t k := by
    have hh := mul_nonneg (sub_nonneg.mpr (sign_bound k).1)
      (mul_nonneg (sq_nonneg (k:ℝ)) (pair_pos b ht k).le)
    change 0 ≤ _ * powerPair n t k at hh
    unfold f
    linarith only [hh,zig_nn b ht k]
  have h0 := (exp_pos _).le.trans hq
  have hh := ((powerPair_sum_zero b ht).sub (powerPair_sum_half b ht)).sub (zig_sum b ht)
  have hh' := (hasSum_nat_add_iff' 2).mpr hh
  change HasSum (fun k => f (k+3)) (_ - ∑ i ∈ range 2, f (i+1)) at hh'
  simp only [sum_range_succ,sum_range_zero,zero_add,hz.1,hz.2,sub_zero] at hh'
  have hb := small_tail b ht hq hu hh' he
  have hp := rate_pos (Fin.pos b) ht
  have hc := le_hasSum (zig_sum b ht) 0 (fun j _ => zig_nn b ht _)
  norm_num [zig,signK] at hc
  field_simp at hb
  apply le_of_mul_le_mul_left _ (standard_pos (Fin.pos b) ht)
  linarith only [hb,mul_le_mul_of_nonneg_right hc (show 0 ≤ rate n t*q^6 by positivity)]

def relativeCost (A q : ℝ) := 2*A+20*A*q^6-1

theorem relative_factor (hn : 0 < n) (ht : 0 < t) (ha : rate n t ≤ A)
    (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6) :
    fraction n t ≤ factor n t*(fraction n t+relativeCost A q*gap n t) := by
  have hh := relative_joint ⟨0,hn⟩ ht hq hu
  have hl : (2*rate n t + 20*rate n t*q^6)*gap n t ≤
      (2*A+20*A*q^6)*gap n t := by
    have := (gap_range hn ht).1
    have := (exp_pos _).le.trans hq
    gcongr
  have hr : ratio n t*opposite n t ≤ fraction n t+relativeCost A q*gap n t := by
    unfold gap relativeCost at *;linarith only [hh,hl]
  have hp : 0 < factor n t := by
    unfold factor; exact mul_pos (mul_pos (ratio_pos _ ht) (ratio_pos _ ht)) (ratio_pos _ ht)
  apply le_trans _ (mul_le_mul_of_nonneg_left hr hp.le)
  rw [ratio_identity hn ht,factor];exact le_of_eq (by ring)
end
end HeatKernel.FirstFoot.Ensemble
