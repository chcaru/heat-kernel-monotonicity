/-
Translate the short overlap to the heat time and match the bridge bound.
-/
import ClassicalGroups.FiveSlope

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak.Narrow
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}

theorem first_log (b : Fin n) (w : Span n T) :
    HasDerivAt (ShortTime.profile b) (slope n T) T := by
  have ht := w.pos
  have h := ((size_derivative w).1.log (normalized_pos w.npos ht).ne')
  have he := ((((((hasDerivAt_id' T).log ht.ne').const_mul (ShortTime.order n)).const_add
    (scale0 n + ((n:ℝ)-1)*log 2 - log (↑(n-1).factorial))).add
    ((hasDerivAt_const T (ShortTime.rho n)).div (hasDerivAt_id' T) ht.ne')).sub
    ((hasDerivAt_id' T).const_mul (ShortTime.decay n))).add h
  refine (he.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with t ht
    exact temporal b ht
  rw [slope]
  ring

theorem derivative (b : Fin n) (ht : 0 < t) (w : Span n (π^2/t)) :
    deriv (F b) t = (-(π^2/t)/t*F b t)*slope n (π^2/t) := by
  have hn : 2 ≤ n := by have := w.degree;omega
  have h := ((Transitions.time_analytic hn b t ht).differentiableAt.hasDerivAt.log
    (value_pos b ht).ne')
  have he := (first_log b w).comp t (invert ht)
  have hi : ShortTime.profile b ∘ (fun x => π^2/x) = fun x => log (F b x) := by
    ext x
    simp only [Function.comp_apply,ShortTime.profile,ShortTime.flip_flip,F]
  rw [hi] at he
  have ha : deriv (F b) t / F b t = slope n (π^2/t) * (-(π^2/t)/t) := h.unique he
  rw [(div_eq_iff (value_pos b ht).ne').mp ha]
  ring

theorem negative (hn : 14 ≤ n) (hc : n ≤ 15) (b : Fin n) (hl : π^2/(6*n) ≤ t)
    (hu : n*t ≤ 4) : deriv (F b) t < 0 := by
  have hr : (14:ℝ) ≤ n := by exact_mod_cast hn
  have hn' := Fin.pos b
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hl
  rw [div_le_iff₀ (by positivity)] at hl
  rcases le_total (n*t) (π^2/5) with h|h
  · have w : Span n (π^2/t) := by
      refine ⟨hn,hc,?_,?_⟩
      · rw [le_div_iff₀ ht];linarith
      rw [div_le_iff₀ ht];linarith
    rw [derivative b ht w]
    exact mul_neg_of_neg_of_pos (velocity_neg b ht) (slope_pos w)
  have hπ : π^2 < 9.87 := by nlinarith [pi_lt_d4,pi_pos]
  have hb : 1.97 ≤ n*t := by nlinarith [pi_gt_d2]
  have hh : 7.93 ≤ n*t*(6-n*t) := by nlinarith
  apply Bridge.negative (by omega) b ht
  linarith [mul_le_mul (show 15 ≤ (n:ℝ)+1 by linarith) hh (by norm_num) (by linarith)]
end
end HeatKernel.FirstFoot.EarlyPeak.Narrow
