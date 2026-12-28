/-
Absorb shifts of absolute value at least two into a summable Gaussian after tilting by the energy.
-/
import ClassicalGroups.ExtraRows

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def tilt (m : ℕ) := 2*log m

theorem tilt_limit : ∀ᶠ m : ℕ in atTop, tilt m + 1 ≤ m/3 := by
  have hh := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/12)),
    eventually_ge_atTop 6] with m h hm
  have hn : (6:ℝ) ≤ m := by exact_mod_cast hm
  have he := (div_lt_iff₀ (show 0 < (m:ℝ) by linarith)).mp (show log m/m < 1/12 from h)
  rw [tilt]
  linarith

theorem factor_seven : (7:ℝ) ≤ exp 2 := by
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2) 5
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith

theorem crude (w : Scale m T z) (k : ℤ) (q : ℕ) (ha : a ≤ m) (hr : r ≤ m) :
    2^r * |B (a+q) r (k:ℝ) T| ≤
      2^a * (14^q * exp (2*m+T/3*(k:ℝ)^2)) := by
  have ht := w.pos
  have hz : ‖(T:ℂ)‖ ≤ T := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hh := CentralCheck.column_entry (q:=a+q) (r:=r) k
    (le_trans (by exact_mod_cast hr) w.win.order) hz
  have he : (↑(B (a+q) r (k:ℝ) T):ℂ) = B (a+q) r (k:ℂ) T := by simp [B]
  rw [← he,Complex.norm_real,Real.norm_eq_abs] at hh
  have h1 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2*(7/6)) hr
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) ha
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [← mul_pow,show (2:ℝ)*(7/6)*3 = 7 by norm_num] at h3
  have h4 := (mul_le_mul h3 (pow_le_pow_left₀ (by norm_num : 0 ≤ (6:ℝ))
    (by norm_num : (6:ℝ) ≤ 14) q) (by positivity) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) factor_seven m) (by positivity))
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^r)).trans ?_
  rw [pow_add,show (6:ℝ)^a = 2^a * 3^a by rw [← mul_pow];norm_num,exp_add,
    mul_comm (2:ℝ) (m:ℝ),exp_nat_mul]
  rw [mul_pow] at h4
  convert mul_le_mul_of_nonneg_right h4
    (show 0 ≤ 2^a * exp (T/3*(k:ℝ)^2) by positivity) using 1 <;> ring

theorem gap_exponent (w : Scale m T z) (hh : tilt m + 1 ≤ m/3)
    {Y : ℝ} (h : 4 ≤ Y) :
    2*m+T/3*Y+(tilt m-T)*Y ≤ tilt m-T+(1-Y) := by
  have ha : 2*m ≤ T := by nlinarith [w.left,w.eq]
  have hp : 0 ≤ tilt m := mul_nonneg (by norm_num) (log_natCast_nonneg _)
  linarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ Y by linarith),
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sub_nonneg.mpr h)]

theorem large_shift (w : Scale m T z) (hh : tilt m + 1 ≤ m/3)
    {k : ℤ} (hk : 4 ≤ (k:ℝ)^2) (q : ℕ) (ha : a ≤ m) (hr : r ≤ m) :
    2^r * |B (a+q) r (k:ℝ) T| * exp ((tilt m-T)*(k:ℝ)^2) ≤
      2^a * (14^q * (m^2 * W m T * exp (1-(k:ℝ)^2))) := by
  refine (mul_le_mul_of_nonneg_right (crude w k q ha hr) (exp_pos _).le).trans ?_
  rw [mul_assoc,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (exp_le_exp.mpr (gap_exponent w hh hk)).trans ?_
  have h : exp (tilt m) = (m:ℝ)^2 := by
    have := w.rank
    rw [tilt,two_mul,exp_add,exp_log (by positivity : 0 < (m:ℝ)),sq]
  rw [exp_add,exp_sub,h,W,exp_neg,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (by positivity) (ell_one w)) (by positivity)) (by positivity)
end
end HeatKernel.FirstFoot.Layer
