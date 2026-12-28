/-
Convert the single inverse-time crossing and nondegeneracy to the original time parameter.
-/
import ClassicalGroups.FiniteZero

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}


theorem first_log (b : Fin n) (w : Range n T) :
    HasDerivAt (ShortTime.profile b) (slope n T) T := by
  have ht := w.pos
  have h := ((jets w).1.log (normalized_pos w.npos ht).ne')
  have he := ((((((hasDerivAt_id' T).log ht.ne').const_mul (ShortTime.order n)).const_add
    (scale0 n + ((n:ℝ)-1)*log 2 - log (↑(n-1).factorial))).add
    ((hasDerivAt_const T (ShortTime.rho n)).div (hasDerivAt_id' T) ht.ne')).sub
    ((hasDerivAt_id' T).const_mul (ShortTime.decay n))).add h
  refine (he.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with t ht
    exact temporal b ht
  rw [slope]
  ring

theorem derivative (b : Fin n) (ht : 0 < t) (w : Range n (π^2/t)) :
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

theorem velocity_neg (b : Fin n) (ht : 0 < t) :
    -(π^2/t)/t*F b t < 0 := mul_neg_of_neg_of_pos
  (div_neg_of_neg_of_pos (neg_neg_of_pos (flip_pos ht)) ht) (value_pos _ ht)

theorem strict_turn (b : Fin n) (ht : 0 < t) (h : Turn n (π^2/t)) :
    deriv (F b) t = 0 ∧ deriv (deriv (F b)) t < 0 := by
  have hn : 2 ≤ n := by have := h.degree;omega
  refine ⟨by rw [derivative b ht h.toRange,h.critical,mul_zero],?_⟩
  obtain ⟨a,ha,hv⟩ := slope_deriv h.toRange
  have hd := (Transitions.time_analytic hn b t ht).differentiableAt.hasDerivAt
  have hs := ((((invert ht).neg.div (hasDerivAt_id' t) ht.ne').mul hd).fun_mul
    (ha.comp t (invert ht)))
  have e : deriv (F b) =ᶠ[𝓝 t] fun r => -(π^2/r)/r*F b r*slope n (π^2/r) := by
    filter_upwards [lt_mem_nhds ht,(invert ht).continuousAt.eventually (lt_mem_nhds h.strict)]
      with r hr hu
    exact derivative b hr ⟨h.degree,le_of_lt hu⟩
  rw [(hs.congr_of_eventuallyEq e).deriv]
  simp only [Function.comp_apply,h.critical,mul_zero,zero_add,Pi.neg_apply,Pi.div_apply,Pi.mul_apply]
  exact mul_neg_of_neg_of_pos (velocity_neg b ht)
    (mul_pos_of_neg_of_neg hv (div_neg_of_neg_of_pos (neg_neg_of_pos (flip_pos ht)) ht))


namespace Turn
variable (h : Turn n T)
include h

theorem critical_time (b : Fin n) :
    deriv (F b) (π^2/T) = 0 ∧ deriv (deriv (F b)) (π^2/T) < 0 :=
  strict_turn b (flip_pos h.pos) (by rw [ShortTime.flip_flip];exact h)

theorem early (b : Fin n) (ht : 0 < t) (he : t < π^2/T) : 0 < deriv (F b) t := by
  have hh : T < π^2/t := by rw [lt_div_iff₀ ht]; linarith [(lt_div_iff₀ h.pos).mp he]
  rw [derivative b ht (h.mono hh.le)]
  apply mul_pos_of_neg_of_neg (velocity_neg b ht)
  exact (anti h.degree (Set.mem_Ici.mpr h.rank) (Set.mem_Ici.mpr (h.rank.trans hh.le)) hh).trans_eq
    h.critical

theorem after (b : Fin n) (he : π^2/T < t) (hu : t ≤ π^2/(6*n)) :
    deriv (F b) t < 0 := by
  have ht := (flip_pos h.pos).trans he
  have hp := h.nreal
  have hs : 6*n ≤ π^2/t := by
    rw [le_div_iff₀ ht]; linarith [(le_div_iff₀ (by positivity : 0 < 6*(n:ℝ))).mp hu]
  have hh : π^2/t < T := by rw [div_lt_iff₀ ht];linarith [(div_lt_iff₀ h.pos).mp he]
  rw [derivative b ht ⟨h.degree,hs⟩]
  apply mul_neg_of_neg_of_pos (velocity_neg b ht)
  exact h.critical.symm.trans_lt
    (anti h.degree (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr h.rank) hh)

end Turn
end
end HeatKernel.FirstFoot.EarlyPeak
