/-
Forward differences lower the order at a repeated origin and preserve a distinct turn.
-/
import FirstFoot.DualVanish

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

def jump : ℂ := 2*π*I

def rotor (y : ℝ) := Complex.exp (jump*y)

theorem jump_ne : jump ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero

theorem rotor_ne {y : ℝ} (hy : 0 < y) (hu : y < 1) : rotor y ≠ 1 := by
  intro he
  obtain ⟨j,hj⟩ := Complex.exp_eq_one_iff.mp he
  rw [mul_comm] at hj
  have hi : y = (j:ℝ) := Complex.ofReal_injective (by
    rw [Complex.ofReal_intCast]
    exact mul_right_cancel₀ jump_ne hj)
  rw [hi] at hy hu
  have h0 : 0 < j := by exact_mod_cast hy
  have h1 : j < 1 := by exact_mod_cast hu
  omega

def diagonal (k j : ℕ) : ℂ := (k.choose j:ℂ) * jump^(k-j)

theorem character_next (n k : ℕ) (y : ℝ) (i : ℕ) :
    character n k y 0 ((i+1:ℕ):ℤ) = rotor y *
      (character n k y 0 i + ∑ j ∈ range k, diagonal k j * character n j y 0 i) := by
  have he : xi n ((i+1:ℕ):ℤ) = xi n i + jump := by
    unfold xi freq jump
    push_cast
    ring
  have ha : (xi n i + jump)^k =
      (xi n i)^k + ∑ j ∈ range k, diagonal k j * (xi n i)^j := by
    rw [add_pow,sum_range_succ,add_comm]
    simp only [Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,mul_one]
    congr 1
    exact sum_congr rfl fun j _ => by unfold diagonal; ring
  simp only [character,he,sub_zero,ha,add_mul,Complex.exp_add,rotor]
  simp only [← mul_assoc,← sum_mul]
  ring

end DualHeat

end
end HeatKernel.FirstFoot
