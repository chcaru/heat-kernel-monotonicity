/-
Mixed second variations of the power sums in arbitrary tangent directions.
-/
import ClassicalGroups.Variation

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {P : group T} {X Y : Op E}

theorem mixed_moment (P : group T) (hx : X ∈ T.lie) (hy : Y ∈ T.lie) (k : ℕ) :
    along hx (along hy (fun Q => moment Q (k+1))) P =
      (k+1:ℝ) / 4 * (tr ((dPower (B P) (dB P X) k * rep P + wave P k * X) * Y)).re := by
  unfold along
  have hd := ray_deriv hx P 0
  rw [ray_zero,mul_one] at hd
  have hh := ((pow_deriv (B_deriv P hx) k).fun_mul hd).mul_const Y
  have hs := ((realTr_deriv hh).const_mul ((k+1:ℝ) / 4)).deriv
  have he := fun Q => first_moment Q hy k
  unfold along at he
  simp_rw [he]
  simpa only [ray_zero,mul_one,wave,mul_assoc] using hs

theorem hess_moment (hp : P * P = 1) (hx : X ∈ T.lie) (hy : Y ∈ T.lie) (k : ℕ) :
    along hx (along hy (fun Q => moment Q (k+1))) P =
      (k+1:ℝ)/2 * (0^k * traceForm ((1-B P) * X * (1-B P)) Y -
        1^k * traceForm (B P * X * B P) Y) := by
  rw [mixed_moment P hx hy,traceForm_skew ((positive_space hp).on_lie hx),
    traceForm_skew ((positive_space hp).other.on_lie hx)]
  have hz := trace_anti (dB_dual P hx) hy
  cases k with
  | zero =>
    rw [show dPower (B P) (dB P X) 0 = 0 by simp [dPower],zero_mul,zero_add,wave,
      pow_zero,one_mul,zero_wave hp,two_smul,add_mul,add_mul,sub_mul,map_add,map_add,map_sub,hz]
    simp
    ring
  | succ k =>
    rw [dB_wave hp,add_mul,map_add,hz,add_zero,zero_pow (Nat.succ_ne_zero _),one_pow]
    ring
end Polar
end
end HeatKernel.ClassicalGroups
