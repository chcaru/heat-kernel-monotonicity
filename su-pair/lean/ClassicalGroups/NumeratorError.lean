/-
Uniform O(1/T) after the leading power of T is removed.
-/
import ClassicalGroups.PrimaryError

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

def stripCost (p : ℕ) : ℝ := 4 + 2^(p+1)*(p+1:ℝ) + 2*(p+1:ℝ)^2*cap p

theorem stripCost_pos (p : ℕ) : 0 < stripCost p := by
  have := cap_pos p
  unfold stripCost
  positivity

theorem strip_error (W : Window (p+1+1) (T/2)) (hs : ‖s‖ < 2/5)
    (he : 1 ≤ 2*↑(p+1:ℕ)*s.re) :
    ‖bankC (p+1) T s - mainTerm p T s‖ ≤ stripCost p*T^p/T := by
  have ht : 1 ≤ T := by linarith [W.large]
  have hT : 0 < T := by linarith
  have h1 : ‖s‖ ≤ 1 := by linarith
  have h := (bank_bound W).2 s (by simpa)
  have hf := exp_decay (T/4) (by positivity)
  rw [neg_div] at h
  have h3 := last_error _ hT h1 he
  have hd := primary_error p ht h1
  rw [show bankC (p+1) T s - mainTerm p T s =
    (bankC (p+1) T s-primary (p+1) T s) +
    ((1+s)^(p+1)*Complex.exp (-2*T*s)+
      ((∑ q ∈ range (p+1), part (p+1) T s q)-mainTerm p T s)) by rw [split_primary];ring]
  refine (norm_add_le _ _).trans ((add_le_add (h.trans hf)
    ((norm_add_le _ _).trans (add_le_add h3 hd))).trans ?_)
  rw [allowance,stripCost]
  push_cast
  have hpow : 1 ≤ T^p := one_le_pow₀ ht
  field_simp
  linarith only [hpow,mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ (2:ℝ)^(p+1)*(p+1:ℝ) by positivity)]

def multiplier (p : ℕ) (T : ℝ) := (-1:ℝ)^(p+1)*p.factorial/(2*T)^p

def small (p : ℕ) (T : ℝ) (s : ℂ) :=
  (multiplier p T:ℂ)*(bankC (p+1) T s-mainTerm p T s)

theorem small_bound (W : Window (p+1+1) (T/2)) (hs : ‖s‖ < 2/5)
    (he : 1 ≤ 2*↑(p+1:ℕ)*s.re) :
    ‖small p T s‖ ≤ p.factorial*stripCost p/T := by
  have hT : 0 < T := by linarith [W.pos]
  rw [small,norm_mul,Complex.norm_real,Real.norm_eq_abs,multiplier,abs_div,abs_mul,
    abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (strip_error W hs he) (by positivity)).trans ?_
  have := stripCost_pos p
  rw [mul_pow]
  field_simp
  have hpow : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
  nlinarith


theorem small_diff (W : Window (p+1+1) (T/2)) :
    DifferentiableOn ℂ (small p T) (Metric.ball 0 (2/5)) := by
  have hp : Differentiable ℂ (primary (p+1) T) := by
    apply Differentiable.fun_sum
    exact fun _ _ => weight_diff T _
  have h : DifferentiableOn ℂ (bankC (p+1) T) (Metric.ball 0 (2/5)) := by
    simpa only [Pi.add_def,sub_add_cancel] using (bank_bound W).1.add hp.differentiableOn
  exact (h.sub (show DifferentiableOn ℂ (mainTerm p T) _ by unfold mainTerm;fun_prop)).const_mul _

theorem small_real (p : ℕ) (ht : 0 < T) (D : ℝ) :
    small p T D =
      ↑(p.factorial/(2*T)^p*signedBank (p+1) T D-D^p*(1-D)) := by
  rw [small,mainTerm,leading,multiplier]
  push_cast
  rw [bank_real]
  have hh : (-1:ℂ)^(p+1)*(-2*T)^p = -(2*(T:ℂ))^p := by
    rw [pow_succ,mul_right_comm,← mul_pow]
    ring_nf
  have hu : (p.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
  have hf : (T:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  linear_combination (-((D:ℂ)^(p+1)-D^p)) * hh
end
end HeatKernel.FirstFoot.Cold
