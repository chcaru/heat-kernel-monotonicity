/-
The square of a periodized kernel and the periodization of its square.
Pair opposite nonzero shifts. The resulting exact identity at c = 0
is the step from a period to twice that period.
-/
import FirstFoot.CircleAddition

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

variable {T c : ℝ}

/-- Remove the central term, then pair equally spaced images. -/
theorem pair_sum {f : ℤ → ℝ} {L : ℝ} (hf : HasSum f L) :
    HasSum (fun j : ℕ => f (↑j+1)+f (-(↑j+1))) (L-f 0) := by
  have h := (hasSum_nat_add_iff' 1).mpr hf.nat_add_neg
  simpa [show L+f 0-(f 0+f 0) = L-f 0 by ring] using h

def step (T : ℝ) (j : ℕ) := ((j:ℝ)+1)*(2*T)

theorem step_ge (ht : 0 < T) (j : ℕ) : 2*T ≤ step T j :=
  le_mul_of_one_le_left (by positivity) (by simp)

theorem step_pos (ht : 0 < T) (j : ℕ) : 0 < step T j :=
  (show 0 < 2*T by positivity).trans_le (step_ge ht j)

theorem pair_K (hc : Valid c) (ht : 0 < T) (x : ℝ) :
    HasSum (fun j : ℕ => k c (x+step T j)+k c (x-step T j)) (K T c x-k c x) := by
  simpa only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_zero,
    zero_mul, add_zero, neg_mul, ← sub_eq_add_neg, step] using pair_sum (hc.sum ht x)

theorem midpoint_K (hc : Valid c) (ht : 0 < T) :
    HasSum (fun j : ℕ => 2*k c (step T j-T)) (K T c T) := by
  refine (hc.sum ht T).nat_add_neg_add_one.congr_fun fun j => ?_
  rw [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
    show T+(j:ℝ)*(2*T) = step T j-T by unfold step; ring,
    show T + -((j:ℝ)+1)*(2*T) = -(step T j-T) by unfold step; ring,
    k_neg, two_mul]

theorem Valid.sq (hc : Valid c) : c^2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨hc.1.le,hc.2⟩)

def factor (c d : ℝ) := -4*c/(cosh d+1-2*c^2)

theorem square_sum (hc : Valid c) (ht : 0 < T) (x y : ℝ) :
    HasSum (fun j : ℕ => factor c (step T j) * (K T c x-K T c y))
      (K T c x ^ 2 - K T c y ^ 2 - (W T c x-W T c y)) := by
  have hs := pair_sum ((cross_sum hc hc ht x).sub (cross_sum hc hc ht y))
  rw [cross_same, cross_same, ← sq, ← sq] at hs
  refine hs.congr_fun fun j => ?_
  have h := cross_pair hc hc ht x y (↑j+1)
  rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at h
  have ha := one_lt_cosh.mpr (step_pos ht j).ne'
  unfold factor
  unfold step at ha ⊢
  generalize cosh (((j:ℝ)+1)*(2*T)) = A at *
  have hd : 0 < A+1-2*c^2 := by linarith only [ha, hc.sq]
  have he : 0 < A-1 := by linarith
  rw [show discr c c A = (A-1)*(A+1-2*c^2) by unfold discr; ring] at h
  rw [div_mul_eq_mul_div, div_eq_iff hd.ne']
  apply (mul_left_cancel₀ he.ne')
  linarith only [h]

theorem square_zero (ht : 0 < T) (x y : ℝ) :
    K T 0 x ^ 2 - K T 0 y ^ 2 = W T 0 x - W T 0 y := by
  have h := square_sum at_zero ht x y
  simp only [factor, mul_zero, zero_div, zero_mul] at h
  exact sub_eq_zero.mp (h.unique hasSum_zero)

theorem double_line (x : ℝ) : k 0 x ^ 2 = 2*k 1 (2*x) := by
  unfold k
  rw [cosh_two_mul, sinh_sq, show cosh x^2+(cosh x^2-1)+1 = 2*cosh x^2 by ring, add_zero]
  field_simp

theorem W_zero (T x : ℝ) : W T 0 x = 2*K (2*T) 1 (2*x) := by
  unfold W K wrapped
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [double_line]
  congr 2
  ring

theorem double_square (ht : 0 < T) (x y : ℝ) :
    K T 0 x ^ 2 - K T 0 y ^ 2 = 2*(K (2*T) 1 (2*x) - K (2*T) 1 (2*y)) := by
  rw [square_zero ht, W_zero, W_zero, mul_sub]

theorem period_split (ht : 0 < T) :
    K T 1 0 = K (2*T) 1 0 + K (2*T) 1 (2*T) := by
  have hs := residue_sum (at_one.sum ht 0) (by decide : 0 < 2) 0
  rw [← hs, ← Finset.range_eq_Ico]
  norm_num [Finset.sum_range_succ]
  unfold K wrapped
  congr 1
  all_goals
    refine tsum_congr fun j => ?_
    congr 1
    ring

end
end HeatKernel.FirstFoot.Circle
