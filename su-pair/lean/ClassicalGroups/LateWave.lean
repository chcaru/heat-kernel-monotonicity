/-
The renormalized time derivative for SU(n) at the first scalar. The complete infinite tail tends to zero.
-/
import ClassicalGroups.CentralTime
import Mathlib.Analysis.Normed.Group.Tannery

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

def normalized (t : ℝ) (m : Fin n → ℤ) := exp (t*first n) * decay t m

def dominant (m : Fin n → ℤ) := if first n = casimir m then decay 0 m else 0

theorem normalized_eq (t : ℝ) (m : Fin n → ℤ) :
    normalized t m = exp (-(t*(casimir m - first n))) * decay 0 m := by
  rw [normalized,decay,decay,wave,wave,neg_zero,zero_mul,exp_zero,
    show -(t*(casimir m-first n)) = t*first n + (-t)*casimir m by ring,exp_add]
  ring

theorem active (hn : 2 ≤ n) {m : Fin n → ℤ} (hm : decay 0 m ≠ 0) :
    first n ≤ casimir m := by
  have hs : size m ≠ 0 := fun h => hm (by simp [decay,wave,h])
  rcases spectral_gap (by omega) hs with h | h | ⟨h,_⟩
  · exact (hm (by simp [decay,h])).elim
  · exact h.le
  · exact h.le

theorem normalized_limit (hn : 2 ≤ n) (m : Fin n → ℤ) :
    Tendsto (fun t => normalized t m) atTop (𝓝 (dominant m)) := by
  by_cases h : first n = casimir m
  · simp [normalized_eq,dominant,h]
  by_cases hm : decay 0 m = 0
  · simp [normalized_eq,dominant,hm]
  have hp := sub_pos.mpr ((active hn hm).lt_of_ne h)
  simpa [normalized_eq,dominant,h,Function.comp_def] using
    (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hp)).mul_const (decay 0 m)

theorem normalized_bound (hn : 2 ≤ n) (ht : 2 ≤ t) (m : Fin n → ℤ) :
    ‖normalized t m‖ ≤ exp (2*first n) * mass 1 m := by
  have he : |normalized 2 m| ≤ exp (2*first n) * mass 1 m := by
    rw [normalized,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (by
      simpa using bound_decay hn (show (0:ℝ) < 1 by norm_num) (t := 2) (by norm_num) m)
      (exp_pos _).le
  refine le_trans ?_ he
  rw [Real.norm_eq_abs,normalized_eq,normalized_eq,abs_mul,abs_mul,
    abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
  by_cases h : decay 0 m = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (active hn h))))) (abs_nonneg _)

theorem dominant_sum (hn : 2 ≤ n) : Summable (fun m : Label n => dominant m.val) := by
  let b : Fin n := ⟨0,by omega⟩
  refine ((mass_sum b zero_lt_one).mul_left (exp (2*first n))).of_norm_bounded fun m => ?_
  exact le_of_tendsto (normalized_limit hn m.val).norm
    ((eventually_ge_atTop 2).mono fun _ ht => normalized_bound hn ht _)

theorem asymptotic (hn : 2 ≤ n) (b : Fin n) :
    Tendsto (fun t => -exp (t * first n) * deriv (fun r => density r (scalar b 1)) t)
      atTop (𝓝 (∑' m : Label n, dominant m.val)) := by
  have h := tendsto_tsum_of_dominated_convergence
    ((mass_sum b zero_lt_one).mul_left (exp (2*first n)))
    (fun m => normalized_limit hn m.val)
    ((eventually_ge_atTop 2).mono fun _ ht m => normalized_bound hn ht m.val)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [time_derivative hn b ht,neg_mul_neg,← tsum_mul_left]
  rfl


theorem dominant_sign (hn : 5 ≤ n) {m : Fin n → ℤ} (hs : size m ≠ 0)
    (he : first n = casimir m) : 0 < dominant m := by
  have hp := first_pos (show 2 ≤ n by omega)
  have h : cosine 1 m = cos (2*π/n) := by
    rcases spectral_gap (by omega) hs with hh|hh|⟨_,hh⟩ <;> first | exact hh | linarith
  rw [dominant,if_pos he,decay,wave,h,← he]
  exact mul_pos hp (div_pos (mul_pos (first_cos_pos hn)
    (mul_pos (sq_pos_of_ne_zero hs) (exp_pos _))) (by positivity))

theorem late (hn : 5 ≤ n) (b : Fin n) :
    ∀ᶠ t : ℝ in atTop, deriv (fun r => density r (scalar b 1)) t < 0 := by
  have hn' : 2 ≤ n := by omega
  obtain ⟨m,hm,he⟩ := first_label hn'
  have h : 0 < ∑' m : Label n, dominant m.val := by
    refine (dominant_sum hn').tsum_pos (fun k => ?_) m (dominant_sign hn hm he.symm)
    by_cases h : first n = casimir k.val
    · by_cases hs : size k.val = 0
      · simp [dominant,decay,wave,hs]
      exact (dominant_sign hn hs h).le
    simp [dominant,h]
  filter_upwards [(asymptotic hn' b).eventually (lt_mem_nhds h)] with t ht
  exact neg_of_mul_pos_right ht (neg_nonpos.mpr (exp_pos _).le)
end
end HeatKernel.FirstFoot.Transitions
