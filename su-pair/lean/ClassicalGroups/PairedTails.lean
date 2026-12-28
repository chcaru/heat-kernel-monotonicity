/-
Certified upper bounds on the defects of the first-frequency identities.
-/
import ClassicalGroups.PairedSeries

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {q : ℝ}

theorem powerPair_le (b : Fin n) (ht : 0 < t) (hq : exp (-rate n t) ≤ q) (k : ℕ) :
    powerPair n t k ≤ amplitude n 0 t 0 * envelope q k := by
  rw [powerPair,envelope,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (harmonic_nat (Fin.pos b) ht 0 hq k)) (sq_nonneg _)

theorem near_tail (b : Fin n) (ht : 0 < t) (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6)
    {f : ℕ → ℝ} {Y : ℝ} (h : HasSum (fun k => f (k+1)) Y)
    (hz : f 1 = 0) (he : ∀ k, 2 ≤ k → f k ≤ powerPair n t k) :
    Y ≤ standard n t * (1-gap n t/2) * band q := by
  have hh : HasSum (fun k => f (k+2)) Y := by
    simpa [hz] using (hasSum_nat_add_iff' 1).mpr h
  have h0 := (exp_pos _).le.trans hq
  apply le_trans _ (mul_le_mul_of_nonneg_right (amplitude_le b ht)
    (show 0 ≤ band q by unfold band;positivity))
  exact tail_of_two hh ((abs_nonneg _).trans (amplitude_bound (Fin.pos b) ht 0 0))
    h0 hu fun k hk => (he k hk).trans (powerPair_le b ht hq k)

theorem zig_nn (b : Fin n) (ht : 0 < t) (k : ℕ) : 0 ≤ zig n t k :=
  mul_nonneg (sub_nonneg.mpr (sign_bound _).2) (pair_pos b ht k).le

theorem near_ordinary (b : Fin n) (ht : 0 < t) (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6) :
    1-fraction n t ≤ rate n t*gap n t + 4*rate n t*band q*(1-gap n t/2) := by
  let f := fun k => powerPair n t k - zig n t k/2
  have hh := near_tail b ht hq hu (f := f) ((powerPair_sum_zero b ht).sub
    ((zig_sum b ht).div_const 2)) (by norm_num [f,powerPair,zig,signK])
    (fun k _ => sub_le_self _ (div_nonneg (zig_nn b ht k) zero_le_two))
  have hp := rate_pos (Fin.pos b) ht
  field_simp at hh
  apply le_of_mul_le_mul_left _ (standard_pos (Fin.pos b) ht)
  linarith only [hh]

theorem near_opposite (b : Fin n) (ht : 0 < t) (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6) :
    rate n t*gap n t - 4*rate n t*band q*(1-gap n t/2) ≤ ratio n t*(opposite n t-1) := by
  let f := fun k => signK k*powerPair n t k + zig n t k/2
  have h (k : ℕ) (hk : 2 ≤ k) : f k ≤ powerPair n t k := by
    have hr : (2:ℝ) ≤ k := by exact_mod_cast hk
    have he := mul_nonneg (sub_nonneg.mpr (sign_bound k).2)
      (mul_nonneg (show 0 ≤ (k:ℝ)^2 - 1/2 by nlinarith) (pair_pos b ht k).le)
    unfold f powerPair zig
    linarith only [he]
  have hh := near_tail b ht hq hu (f := f) ((powerPair_sum_half b ht).add
    ((zig_sum b ht).div_const 2)) (by norm_num [f,powerPair,zig,signK]) h
  have hp := rate_pos (Fin.pos b) ht
  field_simp at hh
  apply le_of_mul_le_mul_left _ (standard_pos (Fin.pos b) ht)
  linarith only [hh]


theorem near_joint (b : Fin n) (ht : 0 < t) (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6) :
    1-fraction n t + ratio n t*(opposite n t-1) ≤
      2*rate n t*gap n t + 80*rate n t*q^9 := by
  let f := fun k => powerPair n t k - signK k*powerPair n t k - zig n t k
  have hz : f 1 = 0 ∧ f 2 = 0 := by norm_num [f,powerPair,zig,signK];ring
  have he (k : ℕ) (_ : 3 ≤ k) : f k ≤ 2*amplitude n 0 t 0 * envelope q k := by
    have hh := mul_nonneg (sub_nonneg.mpr (sign_bound k).1)
      (mul_nonneg (sq_nonneg (k:ℝ)) (pair_pos b ht k).le)
    rw [mul_assoc]
    change 0 ≤ _ * powerPair n t k at hh
    unfold f
    linarith only [hh,powerPair_le b ht hq k,zig_nn b ht k]
  have h0 := (exp_pos _).le.trans hq
  have ha : 0 ≤ amplitude n 0 t 0 :=
    (abs_nonneg _).trans (amplitude_bound (Fin.pos b) ht 0 0)
  have hh := ((powerPair_sum_zero b ht).sub (powerPair_sum_half b ht)).sub (zig_sum b ht)
  have hh' := (hasSum_nat_add_iff' 2).mpr hh
  change HasSum (fun k => f (k+3)) (_ - ∑ i ∈ range 2, f (i+1)) at hh'
  simp only [sum_range_succ,sum_range_zero,zero_add,hz.1,hz.2,sub_zero] at hh'
  have hb := tail_of_three hh' (by positivity) h0 hu he
  have hp := rate_pos (Fin.pos b) ht
  have hc : amplitude n 0 t 0 ≤ standard n t := (amplitude_le b ht).trans
    (mul_le_of_le_one_right (standard_pos (Fin.pos b) ht).le (by linarith [(gap_range (Fin.pos b) ht).1]))
  field_simp at hb
  apply le_of_mul_le_mul_left _ (standard_pos (Fin.pos b) ht)
  linarith only [hb,mul_le_mul_of_nonneg_right hc (show 0 ≤ rate n t*q^9 by positivity)]
end
end HeatKernel.FirstFoot.Ensemble
