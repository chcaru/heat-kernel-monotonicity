/-
Uniform bounds for the forward and backward normalizations on a strip.
-/
import ClassicalGroups.MoveRefinement

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip
variable {F : Strip} {j k d : ℕ}

variable {A a v p : ℝ}

theorem Holds.positive (h : Holds F n t) : 0 < n := lt_of_lt_of_le (by have := h.least;omega) h.left

theorem Holds.least_real (h : Holds F n t) : (2:ℝ) ≤ F.L := by exact_mod_cast h.least
theorem Holds.le_n (h : Holds F n t) : (F.L:ℝ) ≤ n := by exact_mod_cast h.left
theorem Holds.n_le (h : Holds F n t) : (n:ℝ) ≤ F.R := by exact_mod_cast h.right

theorem Holds.next_upper (h : Holds F n t) :
    (↑(n+1:ℕ):ℝ)*t*F.L ≤ F.hi.value*((F.L:ℝ)+1) := by
  rw [Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_right h.le_n h.pos.le,
    mul_le_mul_of_nonneg_right h.upper (show (0:ℝ) ≤ F.L+1 by positivity)]

theorem Holds.next_lower (h : Holds F n t) {l : ℝ} (hl : 0 ≤ l)
    (ha : l*F.hi.value*((F.L:ℝ)+1) ≤ 9.869*F.L) : l ≤ rate (n+1) t := by
  have hp : 0 < (F.L:ℝ) := by linarith [h.least_real]
  have := h.pos
  rw [rate,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left h.next_upper hl,ha,
    mul_le_mul_of_nonneg_right pi_sq_range.1 hp.le]

theorem Holds.coeff (h : Holds F n t) {c : ℝ} (hA : rate n t ≤ A)
    (hc : ((F.R:ℝ)-1)*A ≤ 2*c*F.R) : share n*rate (n+1) t ≤ c := by
  have hn := h.positive
  have ht := h.pos
  have hp : 0 < (F.R:ℝ) := by linarith [h.n_le,h.le_n,h.least_real]
  have h1 : share n * rate (n+1) t = ((n:ℝ)-1)/(2*n)*rate n t := by
    rw [share,rate,rate,Nat.cast_succ]
    field_simp;ring
  rw [h1]
  apply le_trans (mul_le_mul_of_nonneg_left hA
    (show 0 ≤ ((n:ℝ)-1)/(2*n) from div_nonneg (by linarith [h.least_real,h.le_n]) (by positivity)))
  have h2 : 0 ≤ A := (rate_pos hn ht).le.trans hA
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left h.n_le h2]

end Strip
end
end HeatKernel.FirstFoot.Ensemble
