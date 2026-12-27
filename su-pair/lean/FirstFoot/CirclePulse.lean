/-
Powers of the rescaled line kernel. Both derivatives are dominated
by multiples of the same integrable pulse.
-/
import FirstFoot.CircleRecurrence
import FirstFoot.CircleSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

def pulse (x : ℝ) := 2*k 1 x
def speed (p : ℕ) (x : ℝ) := -(p:ℝ) * h 1 x * pulse x ^ p

theorem pulse_pos (x : ℝ) : 0 < pulse x := mul_pos (by norm_num) (at_one.pos _)

theorem pulse_le (x : ℝ) : pulse x ≤ 1 := by
  rw [pulse,k,← mul_div_assoc,mul_one, div_le_iff₀ (at_one.denom _)]
  linarith only [one_le_cosh x]

theorem pulse_lt {x : ℝ} (hx : 0 < x) : pulse x < 1 := by
  rw [pulse,k,← mul_div_assoc,mul_one, div_lt_iff₀ (at_one.denom _)]
  linarith only [one_lt_cosh.mpr hx.ne']

theorem h_sq (x : ℝ) : h 1 x ^ 2 = 1-pulse x := by
  rw [h,pulse,k,mul_pow,sinh_sq]
  field_simp
  ring

theorem h_abs (x : ℝ) : |h 1 x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one,h_sq]
  linarith only [pulse_pos x]

theorem h_deriv (x : ℝ) : HasDerivAt (h 1) (pulse x/2) x := by
  have hd := (hasDerivAt_sinh x).div ((hasDerivAt_cosh x).add_const 1) (at_one.denom x).ne'
  have he : (cosh x*(cosh x+1)-sinh x*sinh x)/(cosh x+1)^2 = pulse x/2 := by
    rw [← sq,sinh_sq,pulse,k]
    field_simp
    ring
  rw [he] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp [h,k,div_eq_mul_inv]

theorem pulse_deriv (x : ℝ) :
    HasDerivAt pulse (-h 1 x * pulse x) x := by
  have hd := (((hasDerivAt_cosh x).add_const 1).inv (at_one.denom x).ne').const_mul 2
  have he : 2 * (-sinh x/(cosh x+1)^2) = -h 1 x * pulse x := by
    rw [h,pulse,k]
    field_simp
  rw [he] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp [pulse,k]

theorem pulse_pow (p : ℕ) (x : ℝ) :
    HasDerivAt (fun t => pulse t ^ p) (speed p x) x := by
  obtain _|p := p
  · simpa [speed] using hasDerivAt_const x (1:ℝ)
  have h := (pulse_deriv x).pow (p+1)
  rw [show (↑(p+1:ℕ):ℝ)*pulse x ^ (p+1-1) * (-Circle.h 1 x * pulse x) =
    speed (p+1) x by rw [speed,pow_succ,Nat.add_sub_cancel]; ring] at h
  exact h

theorem speed_deriv (p : ℕ) (x : ℝ) :
    HasDerivAt (speed p) (nextOp p (pulse x ^ p) (pulse x ^ (p+1))) x := by
  have hd := ((h_deriv x).const_mul (-(p:ℝ))).mul (pulse_pow p x)
  have he : -(p:ℝ)*(pulse x/2)*pulse x^p + (-(p:ℝ)*h 1 x)*speed p x =
      nextOp p (pulse x^p) (pulse x^(p+1)) := by
    rw [speed,nextOp,pow_succ]
    linear_combination (p:ℝ)^2 * pulse x^p * h_sq x
  rw [he] at hd
  exact hd

theorem pulse_pow_le {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    pulse x ^ p ≤ pulse x :=
  (pow_le_pow_of_le_one (pulse_pos x).le (pulse_le x) hp).trans_eq (pow_one _)

theorem speed_bound {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    ‖speed p x‖ ≤ p * pulse x := by
  rw [Real.norm_eq_abs,speed,abs_mul,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg p),
    abs_of_pos (pow_pos (pulse_pos x) p)]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left (h_abs x) (Nat.cast_nonneg p)).trans_eq
    (mul_one _)) (pulse_pow_le hp x) (pow_pos (pulse_pos x) p).le (Nat.cast_nonneg _)

theorem accel_bound {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    ‖nextOp p (pulse x ^ p) (pulse x ^ (p+1))‖ ≤
    ((p:ℝ)^2 + p*(p+1/2:ℝ))*pulse x := by
  have hx := pulse_pos x
  rw [Real.norm_eq_abs,nextOp,add_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_left (pulse_pow_le hp x) (by positivity))
    (mul_le_mul_of_nonneg_left (pulse_pow_le (by omega) x) (by positivity))

end
end HeatKernel.FirstFoot.Circle
