/-
Strict decrease at every late time for every degree at least 49.
-/
import ClassicalGroups.LeadingOrbit

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}


theorem profit (hn : 49 ≤ n) (t : ℝ) : totalLoss n t < prize n t := by
  have hi : (49:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h : exp 2.5 < 14 := by
    have he : exp 2.5 ^ 2 = exp 1 ^ 5 := by rw [← exp_nat_mul,← exp_nat_mul];norm_num
    nlinarith only [he,pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 5]
  refine (loss_le hn t).trans_lt ?_
  rw [bill,prize,mul_assoc,← exp_add,cutoff,
    show log n+9/2-n*t-n/4+(n/6+2) = log n + (6.5-n/12) + -(n*t) by ring,
    exp_add,exp_add,exp_log hp,← mul_assoc]
  have he : exp (6.5-n/12) < 14 := (exp_le_exp.mpr (by linarith)).trans_lt h
  apply mul_lt_mul_of_pos_right _ (exp_pos _)
  linarith only [mul_lt_mul_of_pos_left (show 2*exp (6.5-n/12) < 0.8*n by linarith)
    (show 0 < (n:ℝ)^2 by positivity)]

theorem response_sum (hn : 49 ≤ n) (b : Fin n) (ht : 0 < t) :
    HasSum (response (n:=n) t) (-deriv (ShortTime.F b) t) := by
  have hx : 0 < t/2 := by positivity
  have hm : Summable fun m : Label n => decay t m.val := by
    apply ((mass_sum b hx).mul_left (t/2)⁻¹).of_norm_bounded
    intro m
    rw [Real.norm_eq_abs]
    exact bound_decay (by omega) hx (by linarith) _
  have hh : Function.support (fun m : Label n => decay t m.val) ⊆
      {m : Label n | size m.val ≠ 0} := by
    intro m h e
    exact h (by simp [decay,Transitions.wave,e])
  unfold ShortTime.F
  rw [time_derivative (by omega) b ht,neg_neg,← tsum_subtype_eq_of_support_subset hh]
  exact (hm.subtype _).hasSum

theorem decreasing (hn : 49 ≤ n) (b : Fin n) (ht : cutoff n ≤ n*t) :
    deriv (ShortTime.F b) t < 0 := by
  have hp := late_pos hn ht
  obtain ⟨m,h⟩ := prize_le hn hp
  have hh := (response_sum hn b hp).add (loss_sum hn t).hasSum
  have he : prize n t ≤ -deriv (ShortTime.F b) t + totalLoss n t := by
    have hg : HasSum (fun _ : Equiv.Perm (Fin n) => prize n t / (n.factorial:ℝ)) (prize n t) := by
      convert hasSum_fintype (fun _ : Equiv.Perm (Fin n) => prize n t / (n.factorial:ℝ)) using 1
      rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    rw [← hg.tsum_eq,totalLoss,← hh.tsum_eq]
    apply Summable.tsum_le_tsum_of_inj (reorder m) (reorder_inj m)
      (fun p _ => remainder_nn hn ht p) _ hg.summable hh.summable
    intro σ
    exact h.trans ((perm_response m σ t).ge.trans (le_add_of_nonneg_right (loss_nn _ _)))
  linarith only [he,profit hn t]
end
end HeatKernel.FirstFoot.LateTime
