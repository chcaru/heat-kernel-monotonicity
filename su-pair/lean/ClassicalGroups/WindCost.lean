/-
Summing the velocity cost of all the periods beyond the fundamental row.
-/
import ClassicalGroups.TiltPrice

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Middle.Travel
noncomputable section

open ThetaRows Winding RayCount

variable {n : ℕ} {T t : ℝ} (a : Travel n)


def loss (T : ℝ) (i : ℕ) := max (a.path.v T i-2) 0

theorem gap_price (ht : 0 < T) (i : ℕ) :
    a.price T (i+n) = exp (-2*T)*a.price T i := by
  rw [price,Nat.cast_add,(a.path.row T ht).shift,price,← exp_add]
  congr 1;ring

theorem gap_loss (ht : 0 < T) (i : ℕ) : a.loss T (i+n) ≤ a.loss T i + 2 := by
  rw [loss,Nat.cast_add,a.path.shift_velocity ht,add_sub_cancel_right,loss]
  exact max_le (by linarith [le_max_left (a.path.v T i-2) 0])
    (by linarith [le_max_right (a.path.v T i-2) 0])

theorem gap_small (ht : 0 < T) {i : ℕ} (hi : i < n) : a.loss T i = 0 :=
  max_eq_right (sub_nonpos.mpr (a.cap ht hi))

theorem cost_bound (ht : 0 < T) (he : exp (-2*T)*n ≤ 1/8) (m : ℕ) :
    ∑ i ∈ range m, a.loss T i * a.price T i ≤ a.price T 0/2 := by
  have hn : (3:ℝ) ≤ n := by exact_mod_cast a.hn
  have he' : exp (-2*T) ≤ 1/8 := by nlinarith [exp_pos (-2*T)]
  have h0 := a.price_pos T 0
  have hs (k : ℕ) : ∑ i ∈ range k, (a.loss T i+2)*a.price T i ≤
      4*n*a.price T 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hbase :
          ∑ i ∈ range n, (a.loss T i+2)*a.price T i ≤ n*(2*a.price T 0) := by
        refine le_trans (sum_le_card_nsmul _ _ (2*a.price T 0) ?_)
          (by rw [card_range,nsmul_eq_mul])
        intro i hi
        rw [a.gap_small ht (mem_range.mp hi),zero_add]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact exp_le_exp.mpr (neg_le_neg ((a.path.row T ht).strict.monotone (by omega)))
      rcases le_or_gt k n with h|h
      · refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ =>
          mul_nonneg (by linarith [show 0 ≤ a.loss T i from le_max_right _ _])
            (a.price_pos T i).le)) ?_
        linarith [mul_nonneg (show (0:ℝ) ≤ n by positivity) h0.le]
      have hh := ih (k-n) (by have := a.positive;omega)
      have hu : ∑ i ∈ range (k-n), (a.loss T (n+i)+2)*a.price T (n+i) ≤
          2*exp (-2*T) * ∑ i ∈ range (k-n), (a.loss T i+2)*a.price T i := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        rw [add_comm n,a.gap_price ht]
        have hq : a.loss T (i+n)+2 ≤ 2*(a.loss T i+2) := by
          linarith [a.gap_loss ht i,show 0 ≤ a.loss T i from le_max_right _ _]
        linarith only [mul_le_mul_of_nonneg_right hq
          (mul_pos (exp_pos (-2*T)) (a.price_pos T i)).le]
      rw [← Nat.add_sub_of_le h.le,sum_range_add]
      have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*exp (-2*T))
      linarith [mul_le_mul_of_nonneg_right he' (show 0 ≤ (n:ℝ)*a.price T 0 by positivity),
        show 0 ≤ (n:ℝ)*a.price T 0 by positivity]
  rcases le_or_gt m n with h|h
  · rw [sum_eq_zero (fun i hi => by rw [a.gap_small ht (lt_of_lt_of_le (mem_range.mp hi) h),
      zero_mul])]
    positivity
  rw [← Nat.add_sub_of_le h.le,sum_range_add,sum_eq_zero
    (s := range n) (fun i hi => by rw [a.gap_small ht (mem_range.mp hi),zero_mul]),zero_add]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hs (m-n)) (exp_pos (-2*T)).le).trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [add_comm n,a.gap_price ht,mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (a.gap_loss ht i) (a.price_pos _ _).le) (exp_pos _).le
  linarith [mul_le_mul_of_nonneg_right he h0.le]
end
end HeatKernel.FirstFoot.Middle.Travel
