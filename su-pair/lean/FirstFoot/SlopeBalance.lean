/-
At both adjacent real translates the compensated Gaussian has exactly the original total mass.
-/
import FirstFoot.SlopeAverage

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {m : ℕ} {t y : ℝ}

def balance (m : ℕ) (t y x : ℝ) (j : ℤ) :=
  (exp ((j+y)*x-(m+1)*t)-1) * Edge.coeff m t y j

theorem balance_sum (m : ℕ) (ht : 0 < t) (y : ℝ) {x : ℝ} (hx : x = 2*t ∨ x = -(2*t)) :
    HasSum (balance m t y x) 0 := by
  have he : (bank m m y 1).eval t x = exp ((m+1)*t) * total m t y := by
    rcases hx with rfl|rfl
    · simpa [total] using translation m ht y 0
    have hh := translation m ht y (-(2*t))
    rw [neg_add_cancel,show -(2*t)+t = -t by ring,mul_neg,exp_neg] at hh
    rw [total,hh,mul_inv_cancel_left₀ (exp_pos _).ne']
  have h := ((Edge.coeff_spec m ht y x).mul_left (exp (-((m+1)*t)))).sub (total_sum m ht y)
  rw [he,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul,sub_self] at h
  refine h.congr_fun fun j => ?_
  rw [balance,sub_mul,one_mul,← mul_assoc,← exp_add,sub_eq_add_neg (((j:ℝ)+y)*x),add_comm (((j:ℝ)+y)*x)]

theorem tilt_le (m : ℕ) (t : ℝ) (u : ℝ) :
    step (m+1) t * u ≤ t + (exp (u*(2*t)-(m+1)*t)-1)/(m+1) := by
  simp only [step,Nat.cast_succ]
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',div_sub' (by positivity : (m:ℝ)+1 ≠ 0),
    div_le_div_iff_of_pos_right (by positivity)]
  linarith only [add_one_le_exp (u*(2*t)-(m+1)*t)]

theorem tilt_ge (m : ℕ) (t : ℝ) (u : ℝ) :
    -(step (m+1) t * u) ≤ t + (exp (u*(-(2*t))-(m+1)*t)-1)/(m+1) := by
  simpa only [mul_neg,neg_mul] using tilt_le m t (-u)

end SlopeLimit

end
end HeatKernel.FirstFoot
