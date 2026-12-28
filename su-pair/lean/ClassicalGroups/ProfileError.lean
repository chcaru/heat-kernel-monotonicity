/-
An explicit small parameter, from the lower edge to the bulk of the window.
-/
import ClassicalGroups.OrderRecurrence

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def err (m : ℕ) (z : ℝ) := 1/(m*gap z^2)

theorem err_pos (w : Scale m T z) : 0 < err m z := by
  have := w.rank
  have := w.gap_pos
  unfold err
  positivity

theorem err_cost (w : Scale m T z) : 1 ≤ m * err m z := by
  have := w.rank
  have := w.gap_pos
  rw [err,← mul_div_assoc]
  field_simp
  nlinarith [w.gap_lt]

theorem inv_le_err (w : Scale m T z) : 1/m ≤ err m z := by
  have := w.rank
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact err_cost w

theorem err_explicit (w : Scale m T z) : err m z = z/(m*(z-4)) := by
  have := w.rank
  have hz := w.left
  have hh : 0 < z := by linarith
  rw [err,w.gap_sq,show (1-4/z) = (z-4)/z by field_simp]
  rw [← mul_div_assoc,div_div_eq_mul_div,one_mul]

theorem amp_first (w : Scale m T z) :
    |firstRow m T - rho z*ell m T| ≤ err m z * ell m T := by
  obtain ⟨ha,hb,hc⟩ := ratio w le_rfl le_rfl
  have ht := w.pos
  have he : allowance m z (2*m-m-m) = err m z := by
    rw [allowance,show 2*(m:ℝ)-m-m = 0 by ring,zero_mul,zero_add,err]
  rw [he] at hc
  rw [firstRow,ell,row,mul_left_comm (rho z),← mul_sub,abs_mul,abs_of_pos
    (by positivity : 0 < (2*T)^m / m.factorial),mul_left_comm (err m z)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr hb)]
  linarith

theorem amp_second (w : Scale m T z) :
    |row (m+1) m T - rate z*ell m T| ≤
      2*24^1*(err m z * ell m T) := by
  have he := amp_first w
  have hh := row_one w
  rw [w.eq,Nat.cast_add,Nat.cast_one] at hh
  have hm := w.rank
  have hp := ell_pos w
  have hn := err_pos w
  have hz : 0 < z := by linarith [w.left]
  have hr := w.rate_bounds
  have hu := mul_le_mul_of_nonneg_right (err_cost w) hp.le
  have ht := mul_le_mul (le_refl (m:ℝ)) w.right hz.le (Nat.cast_nonneg _)
  have hd := mul_le_mul_of_nonneg_right ht (show 0 ≤ err m z*ell m T by positivity)
  have h1 := mul_le_mul_of_nonneg_right hr.2 hp.le
  have h2 := mul_pos hr.1 hp
  rw [rate] at h1 h2 ⊢
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑m+1 by positivity)
  rw [← abs_of_pos (show (0:ℝ) < ↑m+1 by positivity),← abs_mul,abs_of_pos
    (show (0:ℝ) < ↑m+1 by positivity),abs_le]
  obtain ⟨hl,hh'⟩ := abs_le.mp he
  constructor <;> linarith only [hh,h1,h2,hu,hd,
    mul_nonneg hn.le hp.le,mul_le_mul_of_nonneg_left hl (show 0 ≤ (m:ℝ)*z by positivity),
    mul_le_mul_of_nonneg_left hh' (show 0 ≤ (m:ℝ)*z by positivity)]
end
end HeatKernel.FirstFoot.Layer
