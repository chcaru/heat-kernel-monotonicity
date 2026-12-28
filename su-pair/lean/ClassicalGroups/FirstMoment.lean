/-
The first derivative of every power sum along a tangent direction.
-/
import ClassicalGroups.PowerDifferential

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} (P : group T) {X : Op E}

def dB (Y : Op E) := (1/4:ℂ) • (rep P * Y - Y * star (rep P))

theorem B_deriv (h : X ∈ T.lie) : HasDerivAt (fun s => B (P * ray h s)) (dB P X) 0 := by
  have hd := ray_deriv h P 0
  rw [ray_zero,mul_one] at hd
  have hh := ((hd.fun_add hd.star).add_const (2 • (1:Op E))).const_smul (1/4:ℂ)
  rw [star_mul,Anti.skew h,neg_mul,← sub_eq_add_neg] at hh
  exact hh

theorem dB_trace (h : X ∈ T.lie) (k : ℕ) :
    tr (B P ^ k * dB P X) = tr (wave P k * X) / 2 := by
  have he : tr (B P ^ k * (X * star (rep P))) = -tr (wave P k * X) := by
    rw [← T.tr_dual (wave P k * X),T.dual_mul,Anti.skew_dual h,wave,T.dual_mul,
      B_pow_dual,rep_dual,neg_mul,map_neg,neg_neg,← mul_assoc,tr_cycle,mul_assoc,← mul_assoc,tr_mul _ X]
  rw [dB,mul_smul_comm,map_smul,smul_eq_mul,mul_sub,map_sub,he,← mul_assoc]
  unfold wave
  ring

theorem first_moment (h : X ∈ T.lie) (k : ℕ) :
    along h (fun Q => moment Q (k+1)) P = (k+1:ℝ) / 4 * (tr (wave P k * X)).re := by
  have hd := (realTr_deriv (pow_deriv (B_deriv P h) (k+1))).div_const 2
  apply hd.deriv.trans
  rw [ray_zero,mul_one,tr_pow_deriv,dB_trace P h]
  simp
  ring

def secondTerm (Y : Op E) (k : ℕ) :=
  (dPower (B P) (dB P Y) k * rep P + wave P k * Y) * Y

theorem second_moment (h : X ∈ T.lie) (k : ℕ) :
    along h (along h (fun Q => moment Q (k+1))) P =
      (k+1:ℝ) / 4 * (tr (secondTerm P X k)).re := by
  unfold along
  have hd := ray_deriv h P 0
  rw [ray_zero,mul_one] at hd
  have hh := ((pow_deriv (B_deriv P h) k).fun_mul hd).mul_const X
  have hs := ((realTr_deriv hh).const_mul ((k+1:ℝ) / 4)).deriv
  have he := fun Q => first_moment Q h k
  unfold along at he
  simp_rw [he]
  simpa only [ray_zero,mul_one,secondTerm,wave,mul_assoc] using hs
end Polar
end
end HeatKernel.ClassicalGroups
