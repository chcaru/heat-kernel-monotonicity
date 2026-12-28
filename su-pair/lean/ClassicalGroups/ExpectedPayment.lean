/-
Summable marked payments and the resulting unconditional lower bound on the expected Casimir.
-/
import ClassicalGroups.MarkedShift

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open Moves

def reward (c d e t : ℝ) (m : Config n) (i : Fin n) :=
  marked t m i * polynomial c d e (price m i)

def due (n : ℕ) (c d e : ℝ) := (n:ℝ)*polynomial c d e n-4*c*Weyl.rhoSq n

theorem payoff (c d e t : ℝ) (m : Config n) :
    ∑ i, reward c d e t m i = due n c d e * law t 0 m +
      (4*c*n+2*d)*(law t 0 m*S 0 m)+4*c*(law t 0 m*Q 0 m) := by
  simp_rw [reward,marked_eq,mul_assoc (law t 0 m),← mul_sum]
  by_cases h : Transitions.size m = 0
  · simp [law,mass,volume_eq,h]
  obtain ⟨h0,h1,h2⟩ := selection h
  simp only [due,polynomial,mul_add,mul_left_comm _ c,mul_left_comm _ d,sum_add_distrib,
    ← mul_sum,← sum_mul,h0,h1,h2]
  ring

theorem paid_sum (n : ℕ) (ht : 0 < t) (c d e : ℝ) :
    HasSum (fun m : Config n => ∑ i, reward c d e t m i)
      (due n c d e + 4*c*energy n t 0) := by
  have h : HasSum (fun m : Config n => law t 0 m*S 0 m) 0 := by
    have h' := (law_mean n ht 0).summable.hasSum
    change HasSum _ (mean n t 0) at h'
    rw [symmetric_zero.mean_zero ht n] at h'
    exact h'
  have hh := (((law_sum n ht 0).mul_left (due n c d e)).add (h.mul_left (4*c*n+2*d))).add
    ((symmetric_zero.energy_sum ht n).mul_left (4*c))
  rw [mul_one,mul_zero,add_zero] at hh
  exact hh.congr_fun (payoff _ _ _ _)

theorem price_sum (ht : 0 < t) (d e : ℝ) (i : Fin n) :
    Summable (fun m : Config n => reward 1 d e t m i) := by
  refine (paid_sum n ht 2 0 (d^2+|e|)).summable.of_norm_bounded fun m => ?_
  have h (j : Fin n) : 0 ≤ reward 2 0 (d^2+|e|) t m j := by
    rw [reward,polynomial,zero_mul,add_zero]
    exact mul_nonneg (marked_pos ht _ _) (by positivity)
  refine le_trans ?_ (single_le_sum (f := reward 2 0 (d^2+|e|) t m)
    (fun j _ => h j) (mem_univ i))
  rw [norm_eq_abs,reward,reward,abs_mul,abs_of_nonneg (marked_pos ht _ _)]
  apply mul_le_mul_of_nonneg_left _ (marked_pos ht _ _)
  rw [polynomial,polynomial,abs_le]
  constructor <;> nlinarith [le_abs_self e,neg_le_abs e,sq_nonneg (d+price m i),
    sq_nonneg (d-price m i)]

theorem reward_nonneg (ht : 0 < t) {d e : ℝ} (h : Valid t (polynomial 1 d e)) (i : Fin n) :
    0 ≤ ∑' m : Config n, reward 1 d e t m i := by
  let f := fun m : Config n => reward 1 d e t m i
  let σ := (reverse_inv i).toPerm _
  have hs : Summable f := price_sum ht d e i
  have he : 0 ≤ ∑' m, (f m + f (σ m)) := by
    refine tsum_nonneg fun m => ?_
    change 0 ≤ reward 1 d e t m i + reward 1 d e t (reverseAt m i) i
    rw [reward,reward,marked_balance,reverse_price,mul_assoc (marked t m i),← mul_add]
    exact mul_nonneg (marked_pos ht _ _) (h.full _)
  have hσ : Summable (fun m => f (σ m)) := hs.comp_injective σ.injective
  rw [hs.tsum_add hσ,σ.tsum_eq f] at he
  exact nonneg_of_mul_nonneg_left (show (0:ℝ) ≤ (∑' m, f m) * 2 by linarith) (by norm_num)



theorem move_bound (hn : 0 < n) (ht : 0 < t) (hb : 5.5 ≤ n*t) : MoveBound n t := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h := scaled_valid hp hb
  have he := (paid_sum n ht 1 (slope n (n*t)) (base n (n*t))).tsum_eq
  rw [Summable.tsum_finsetSum (fun i _ => price_sum ht _ _ i)] at he
  have hh := sum_nonneg (s := univ) (fun i _ => reward_nonneg ht h (n := n) i)
  rw [he,due,scaled_coupon hp,div_self hp.ne',coupon] at hh
  rw [MoveBound,fraction,C]
  field_simp
  linarith only [mul_nonneg hp.le hh,hh]
end
end HeatKernel.FirstFoot.Ensemble
