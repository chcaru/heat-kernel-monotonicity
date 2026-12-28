/-
A disk estimate with the exact small factorial.
-/
import ClassicalGroups.FiveRanks

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak.Narrow
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}

theorem analytic_tail (w : Span n T) :
    AnalyticBound (fun z => (∑' v : Fiber n 1, ShortTime.atom v z) - laguerre n z)
      T 1 (exp (exponent T)*exp n) := by
  have h := summing (fun v : Fiber n 1 => ShortTime.atom v) (univ.map ⟨unitLift,inj_lift⟩)
    Subtype.val Subtype.val_injective (exp_pos (exponent T)).le
    (a := (T:ℂ)) (r := 1) atom_diff
    (fun v hv _ hz => tail_point w v (le_of_not_gt fun he => hv (by
      obtain ⟨i,hi⟩ := short_one v (by norm_num;linarith)
      exact mem_map.mpr ⟨i,mem_univ _,hi.symm⟩)) hz)
  simp only [sum_map,Function.Embedding.coeFn_mk,ground] at h
  exact h

theorem factor (w : Span n T) (hz : z ∈ Metric.ball (T:ℂ) 1) :
    ‖reverseFactor n z‖ ≤ 1/10^18 := by
  have ha := (w.disk hz).2.2.1
  have hb : 138 ≤ 2*‖z‖ := by linarith [w.size]
  rw [reverseFactor,norm_div,Complex.norm_natCast,norm_pow,norm_mul,norm_neg,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ (by norm_num) hb (n-1))).trans ?_
  have hn := w.degree
  have hm := w.cap
  rcases show n = 14 ∨ n = 15 by omega with rfl|rfl <;> norm_num [Nat.factorial]

theorem error_bound (w : Span n T) : AnalyticBound (remainder n) T 1 (1/30000) := by
  constructor
  · refine DifferentiableOn.mul ?_ (analytic_tail w).1
    unfold reverseFactor
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz => pow_ne_zero _
      (mul_ne_zero (by norm_num) (w.disk hz).2.2.2)
  intro z hz
  rw [remainder,norm_mul]
  refine (mul_le_mul (factor w hz) ((analytic_tail w).2 _ hz)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← exp_add]
  have he : exp (exponent T + n) ≤ 3^28 := by
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 28)
    rw [← exp_nat_mul,exp_le_exp,exponent]
    norm_num
    linarith [w.upper,w.top]
  linarith
end
end HeatKernel.FirstFoot.EarlyPeak.Narrow
