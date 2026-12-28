/-
Uniform long-time asymptotic for directional derivatives in angular coordinates.
-/
import ClassicalGroups.TraceRemainder

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Spectral
noncomputable section

open Wronskians (Vec)
open Weyl Turns Transitions
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n k : ℕ} {m : Fin n → ℤ} {u v : Vec n} {t s : ℝ}

theorem extra_control (ht : 1 ≤ t) (w : Label n → ℝ) (l : Label n) :
    ‖extra w t l‖ ≤ exp (first n)*‖w l‖ := by
  unfold extra
  split_ifs with h
  · have hu : exp (-(t-1)*(casimir l.val-first n)) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sub_nonneg.mpr ht)) (sub_nonneg.mpr h.le))
    rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_exp,Real.norm_eq_abs (exp _),abs_exp]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (exp_pos _).le hu) (norm_nonneg _)
  rw [norm_zero]
  positivity

theorem extra_limit (w : Label n → ℝ) (hw : Summable w) :
    Tendsto (fun t => ∑' l, extra w t l) atTop (𝓝 0) := by
  rw [← tsum_zero (β := Label n)]
  refine tendsto_tsum_of_dominated_convergence (hw.norm.mul_left (exp (first n))) ?_ ?_
  · intro l
    by_cases h : first n < casimir l.val
    · have ht : Tendsto (fun t : ℝ => -(t-1)) atTop atBot := by
        refine tendsto_atBot.mpr fun b => ?_
        filter_upwards [eventually_ge_atTop (1-b)] with t ht
        linarith
      have hg := tendsto_exp_atBot.comp (ht.atBot_mul_const (sub_pos.mpr h))
      simpa only [extra,if_pos h,zero_mul,Function.comp_def] using
        (hg.mul_const (exp (first n))).mul_const (w l)
    simp only [extra,if_neg h]
    exact tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  exact extra_control ht w

theorem uniform_trace (hn : 3 ≤ n) :
    ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ t : ℝ, 1 ≤ t → ∀ u v : Vec n, Pair u v →
      |exp (t*first n)*deriv (traceLine t u v) 0-2*n*rise u v| ≤ r t := by
  have h0 : 0 < n := by omega
  obtain ⟨w,hw,hb⟩ := major_velocity h0 zero_lt_one
  refine ⟨fun t => (∑' l, extra w t l)/n.factorial,?_,?_⟩
  · simpa only [zero_div] using (extra_limit w hw).div_const (n.factorial:ℝ)
  intro t ht u v h
  have hT := zero_lt_one.trans_le ht
  have ha := ((velocity_sum h0 h hT).mul_left (exp (t*first n))).sub (principal_sum hn u v)
  have hs : Summable (extra w t) := (hw.norm.mul_left (exp (first n))).of_norm_bounded
    (extra_control ht w)
  have hd := ha.norm_le_of_bounded hs.hasSum (fun l => by
    rw [Real.norm_eq_abs];exact cost_excess hn h hT l (hb u v h l))
  rw [Real.norm_eq_abs,mul_left_comm,← mul_sub,abs_mul,Nat.abs_cast] at hd
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hd
end
end HeatKernel.FirstFoot.Spectral
