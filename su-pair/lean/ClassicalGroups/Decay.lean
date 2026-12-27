/-
Gaussian domination for all powers of the spectral parameter and
all exponential weights in the monomial coefficients.
-/
import ClassicalGroups.FiniteMinors

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {t B : ℝ} {i j k : ℕ}

theorem gaussian (ht : 0 < t) (hb : 0 ≤ B) :
    Summable fun j : ℕ => B^j * exp (-G.rate j * t) := by
  have hh : Tendsto (fun j : ℕ => B * exp (-((j:ℝ) * t))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.atTop_mul_const ht (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul B
  refine Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with j hj
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hj.le j)
  rw [mul_pow, ← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  unfold rate
  nlinarith [(show (0:ℝ) ≤ j * (G.shift:ℝ) * t by positivity)]

theorem rate_le (j : ℕ) : G.rate j ≤ 4 * 4^j := by
  have h : (j:ℝ) + 2 ≤ 2 * 2^j := by
    have h' : (j:ℝ) + 1 ≤ 2^j := by
      exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have h' : (G.shift:ℝ) ≤ 2 := by cases G <;> norm_num [shift]
  rw [rate, show (4:ℝ) * 4^j = (2*2^j)*(2*2^j) by
      rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]; ring]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

def bound (i : ℕ) (t : ℝ) (j : ℕ) :=
  (4:ℝ)^i * 2^G.shift * ((4^i * 8)^j * exp (-G.rate j * t))

theorem bound_sum (i : ℕ) (ht : 0 < t) : Summable (G.bound i t) :=
  (G.gaussian ht (show (0:ℝ) ≤ 4^i * 8 by positivity)).mul_left _

theorem bound_weight (i : ℕ) (ht : 0 < t) (hb : 0 ≤ B) :
    Summable fun j => B^j * G.bound i t j := by
  have h := (G.gaussian ht (show (0:ℝ) ≤ B * (4^i * 8) by positivity)).mul_left
    ((4:ℝ)^i * 2^G.shift)
  exact h.congr fun j => by dsimp [bound]; rw [mul_pow B]; ring

theorem term_bound (i k j : ℕ) (t : ℝ) : ‖G.term i k j t‖ ≤ G.bound i t j := by
  rw [term,norm_mul,norm_mul,norm_pow,norm_neg,Real.norm_of_nonneg (G.rate_nn _),
    Real.norm_eq_abs,Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (G.rate_nn _) (G.rate_le _) i) (G.coeff_exp j k)
    (abs_nonneg _) (by positivity)) (exp_pos _).le).trans ?_
  unfold bound
  rw [mul_pow (4:ℝ) (4^j),mul_pow (4^i:ℝ) 8,← pow_mul, mul_comm j i, pow_mul]
  exact le_of_eq (by ring)

theorem term_sum (i k : ℕ) (ht : 0 < t) : Summable (fun j => G.term i k j t) :=
  Summable.of_norm_bounded (G.bound_sum i ht) (fun j => G.term_bound i k j t)

def amplitude (i k : ℕ) (t : ℝ) := ∑' j, G.term i k j t

theorem limit_jet (i k : ℕ) (ht : 0 < t) :
    Tendsto (fun m => G.jet m i k t) atTop (𝓝 (G.amplitude i k t)) := by
  have h (m : ℕ) : G.jet m i k t = ∑' j, G.cutoff m j * G.term i k j t := by
    symm
    apply tsum_eq_sum
    intro j hj
    have hlt : m < j := by simp at hj; omega
    rw [G.cutoff_vanish hlt,zero_mul]
  simp_rw [h]
  apply tendsto_tsum_of_dominated_convergence (G.bound_sum i ht)
  · intro j
    simpa only [one_mul] using (G.cutoff_limit j).mul_const (G.term i k j t)
  exact Eventually.of_forall fun m j => by
    rw [norm_mul, Real.norm_of_nonneg (G.cutoff_nn m j)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (G.cutoff_le m j)).trans
      (G.term_bound i k j t)

theorem amplitude_weight (i : ℕ) (ht : 0 < t) (hb : 0 ≤ B) :
    Summable fun k : ℕ => B^k * ‖G.amplitude i k t‖ := by
  let D := 1 + 2*B
  have hd : 1 ≤ D := by unfold D; linarith
  have hD := G.bound_weight i ht (zero_le_one.trans hd)
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_
    ((summable_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)).mul_right
    (∑' j, D^j * G.bound i t j))
  intro k
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (G.term_sum i k ht).norm)
    (by positivity : 0 ≤ B^k)).trans ?_
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine ((G.term_sum i k ht).norm.mul_left _).tsum_le_tsum ?_ (hD.mul_left _)
  intro j
  by_cases hk : k ≤ j
  · rw [← mul_assoc]
    have h : B ≤ 1/2 * D := by unfold D; linarith
    have hh : B^k ≤ (1/2:ℝ)^k * D^j := by
      refine (pow_le_pow_left₀ hb h k).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hk) (by positivity)
    exact mul_le_mul hh (G.term_bound i k j t) (norm_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hd) _))
  rw [term,G.coeff_vanish (not_le.mp hk),mul_zero,zero_mul,norm_zero,mul_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (zero_le_one.trans hd) _)
    ((norm_nonneg _).trans (G.term_bound i k j t)))
end Family
end
end HeatKernel.ClassicalGroups
