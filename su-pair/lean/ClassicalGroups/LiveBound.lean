/-
Uniform rapid decay of the scalar coefficients on closed positive-time
half-lines. Differentiation in time shifts the row index.
-/
import ClassicalGroups.LiftProfiles

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {t B : ℝ}

theorem term_order (i k j : ℕ) {s t : ℝ} (h : s ≤ t) :
    ‖G.term i k j t‖ ≤ ‖G.term i k j s‖ := by
  simp only [term,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h
    (neg_nonpos.mpr (G.rate_nn _)))) (by positivity)

theorem term_time (i k j : ℕ) (t : ℝ) :
    HasDerivAt (G.term i k j) (G.term (i+1) k j t) t := by
  apply (((hasDerivAt_id' t).const_mul (-G.rate j)).exp.const_mul
    ((-G.rate j)^i * G.coeff j k)).congr_deriv
  rw [term,pow_succ]
  ring

theorem amplitude_time (i k : ℕ) (ht : 0 < t) :
    HasDerivAt (G.amplitude i k) (G.amplitude (i+1) k t) t := by
  have hh : t ∈ Set.Ioi (t/2) := half_lt_self ht
  exact hasDerivAt_tsum_of_isPreconnected (g := G.term i k) (g' := G.term (i+1) k)
    (G.term_sum (i+1) k (half_pos ht)).norm isOpen_Ioi isPreconnected_Ioi
    (fun j s _ => G.term_time i k j s)
    (fun j _ hs => G.term_order _ _ j hs.le) hh (G.term_sum i k ht) hh

theorem uniform_weight (i : ℕ) (ht : 0 < t) (hb : 0 ≤ B) :
    ∃ c : ℕ → ℝ, Summable c ∧ ∀ k s, t ≤ s → B^k * ‖G.amplitude i k s‖ ≤ c k := by
  let D := 1 + 2*B
  have hd : 1 ≤ D := by unfold D; linarith
  have hD := G.bound_weight i ht (zero_le_one.trans hd)
  refine ⟨_,(summable_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)).mul_right
    (∑' j, D^j * G.bound i t j),?_⟩
  intro k s hs
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (G.term_sum i k (ht.trans_le hs)).norm)
    (by positivity : 0 ≤ B^k)).trans ?_
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine ((G.term_sum i k (ht.trans_le hs)).norm.mul_left _).tsum_le_tsum ?_ (hD.mul_left _)
  intro j
  by_cases hk : k ≤ j
  · rw [← mul_assoc]
    have h : B ≤ 1/2 * D := by unfold D; linarith
    have hh : B^k ≤ (1/2:ℝ)^k * D^j := by
      refine (pow_le_pow_left₀ hb h k).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hk) (by positivity)
    exact mul_le_mul hh ((G.term_order i k j hs).trans (G.term_bound i k j t)) (norm_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hd) _))
  rw [term,G.coeff_vanish (not_le.mp hk),mul_zero,zero_mul,norm_zero,mul_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (zero_le_one.trans hd) _)
    ((norm_nonneg _).trans (G.term_bound i k j t)))
end Family
end
end HeatKernel.ClassicalGroups
