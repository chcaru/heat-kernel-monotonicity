/-
A Taylor enclosure on the unit disk followed by eight interval squarings.
-/
import ClassicalGroups.IntervalMultiplication

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck.Bounds
noncomputable section

open ShortTime

variable {m n i j k r : ℕ} {T x y z : ℝ} {a b c : Box}

theorem range (l u : ℤ) (h : (l:ℝ) ≤ x ∧ x ≤ u) :
    Covers ⟨l*radix,u*radix⟩ x := by
  rw [Covers]
  simp only [Int.cast_mul]
  exact ⟨mul_le_mul_of_nonneg_right h.1 radix_pos.le,mul_le_mul_of_nonneg_right h.2 radix_pos.le⟩

theorem symmetric_ok (hd : 0 < k) (hx : |x| ≤ 1/(k:ℝ)) : Covers (symmetric k) x := by
  have ht : |x*k| ≤ 1 := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < k)]
    exact (le_div_iff₀ (by positivity)).mp hx
  have he : Covers ⟨-radix,radix⟩ (x*k) := by
    simpa using range (-1) 1 (by simpa using abs_le.mp ht : ((-1:ℤ):ℝ) ≤ x*k ∧ x*k ≤ ((1:ℤ):ℝ))
  simpa [symmetric,mul_div_cancel_right₀ _ (by positivity : (k:ℝ) ≠ 0)] using he.divide hd

theorem circle_ok : Covers circle (π^2) := by
  have he := (range lowerPi (lowerPi+1) (x:=π^2*digits) (by
    rw [Int.cast_add,Int.cast_one]
    have hd : (0:ℝ) < digits := by unfold digits;positivity
    exact ⟨(div_le_iff₀ hd).mp pi_enclosure.1,(le_div_iff₀ hd).mp pi_enclosure.2⟩)).divide
      (show 0 < 10^17 by decide)
  norm_num [circle,digits] at he ⊢
  exact he

theorem expansion_ok (ha : Covers a x) (k : ℕ) :
    Covers (expansion a k) (∑ i ∈ Finset.range k, x^i/i.factorial) := by
  induction k with
  | zero => rw [Finset.range_zero,sum_empty,expansion];exact zero
  | succ k ih =>
    rw [sum_range_succ,expansion]
    exact ih.add ((ha.pow k).divide (Nat.factorial_pos _))

theorem squares_ok (ha : Covers a x) (k : ℕ) : Covers (squares k a) (x^(2^k)) := by
  induction k with
  | zero => simpa [squares]
  | succ k ih =>
    rw [squares,pow_succ,pow_mul,sq]
    exact ih.mul ih

theorem short_exp (ha : Covers a x) (hx : |x| ≤ 1) :
    Covers (expansion a 30 + symmetric 1000000000000000000000000000000) (exp x) := by
  have hh := (Real.exp_bound hx (n:=30) (by decide)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity))
  have he := (expansion_ok ha 30).add (symmetric_ok
    (show 0 < 1000000000000000000000000000000 by decide) (hh.trans (by
      norm_num [Nat.factorial])))
  simpa using he

theorem Covers.exp (ha : Covers a x) (hl : 0 ≤ x) (hu : x ≤ 128) :
    Covers (exponential a) (Real.exp (-2*x)) := by
  have he := squares_ok (short_exp (ha.neg.divide (show 0 < 128 by decide))
    (by norm_num;rw [abs_le];constructor <;> linarith)) 8
  rw [← exp_nat_mul] at he
  convert he using 2 <;> first | rfl | (push_cast;ring)
end
end HeatKernel.FirstFoot.CentralCheck.Bounds
