/-
Uniform bounds for all Gaussian moments on compact time and turn intervals.
-/
import FirstFoot.WrData
import Mathlib.Analysis.Calculus.SmoothSeries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

def wave (σ : ℕ) (j : ℤ) : ℝ := (-1)^(σ*j.natAbs)

theorem wave_abs (σ : ℕ) (j : ℤ) : |wave σ j| = 1 := by simp [wave]

theorem wave_next (σ : ℕ) (j : ℤ) :
    wave (σ+1) j = (-1)^j.natAbs * wave σ j := by
  rw [wave,wave,add_mul,one_mul,pow_add,mul_comm]

theorem wave_period (σ : ℕ) (j : ℤ) : wave (σ+2) j = wave σ j := by
  rw [wave_next,wave_next,← mul_assoc,← pow_two,← pow_mul,mul_comm j.natAbs,
    pow_mul,neg_one_sq,one_pow,one_mul]

def atom (σ k : ℕ) (j : ℤ) (y t x : ℝ) : ℝ :=
  wave σ j * (j+y)^k * exp (-t*(j+y)^2 + (j+y)*x)

def moment (σ k : ℕ) (y t x : ℝ) : ℝ := ∑' j, atom σ k j y t x

def envelope (k : ℕ) (a R : ℝ) (j : ℤ) :=
  (k.factorial:ℝ) * exp ((R+2)^2/(4*a)+R) * exp (-|(j:ℝ)|)

theorem envelope_sum (k : ℕ) (a R : ℝ) : Summable (envelope k a R) := by
  apply Summable.mul_left
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using summable_exp_neg_nat

variable {y t x a R : ℝ}

theorem complete (ha : 0 < a) (ht : a ≤ t) (hx : |x| ≤ R) (u : ℝ) :
    2*|u| + (-t*u^2+u*x) ≤ (R+2)^2/(4*a) := by
  have hu : u*x ≤ |u| * R := calc
    _ ≤ |u*x| := le_abs_self _
    _ = |u| * |x| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hv : (R+2)*|u|-a*u^2 ≤ (R+2)^2/(4*a) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*a)).mpr
    have hs := sq_nonneg (2*a*|u|-(R+2))
    rw [sub_sq,mul_pow, sq_abs] at hs
    linarith only [hs]
  linarith only [hu,hv,mul_le_mul_of_nonneg_right ht (sq_nonneg u)]

theorem estimate (σ k : ℕ) (j : ℤ) (ha : 0 < a) (ht : a ≤ t) (hy : |y| ≤ R)
    (hx : |x| ≤ R) : ‖atom σ k j y t x‖ ≤ envelope k a R j := by
  let u := (j:ℝ)+y
  have hu : |(j:ℝ)| ≤ |u|+R := by
    have h := abs_sub (u) y
    rw [show u-y = j from add_sub_cancel_right _ _] at h
    exact h.trans (by gcongr)
  have hh := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
    (pow_div_factorial_le_exp |u| (abs_nonneg _) k)
  rw [mul_comm] at hh
  rw [Real.norm_eq_abs,atom,abs_mul,abs_mul,wave_abs,one_mul,abs_pow,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [envelope,mul_assoc,mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith only [hu,complete ha ht hx u]

theorem atom_sum (σ k : ℕ) (y x : ℝ) (ht : 0 < t) :
    Summable fun j => atom σ k j y t x := by
  refine Summable.of_norm_bounded (envelope_sum k t (|x|+|y|)) fun j => ?_
  exact estimate σ k j ht le_rfl (le_add_of_nonneg_left (abs_nonneg _))
    (le_add_of_nonneg_right (abs_nonneg _))

end Gaussian

end
end HeatKernel.FirstFoot
