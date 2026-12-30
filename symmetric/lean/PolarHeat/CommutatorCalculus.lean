/-
Lie bracket identities for associative algebras used in the joint root decomposition.
-/
import Mathlib.Tactic.NoncommRing
import PolarHeat.ExponentialFlow

open Filter

namespace PolarHeat
noncomputable section

namespace Bracket

variable {R : Type} [Ring R]

theorem cyclic (a b c : R) : ⁅⁅a,b⁆,c⁆ + ⁅⁅b,c⁆,a⁆ + ⁅⁅c,a⁆,b⁆ = 0 := by
  simp only [Ring.lie_def]
  noncomm_ring

theorem flip (a b : R) : ⁅a,b⁆ = -⁅b,a⁆ := by
  simp only [Ring.lie_def,neg_sub]

theorem add_right (a b c : R) : ⁅a,b+c⁆ = ⁅a,b⁆ + ⁅a,c⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

theorem add_left (a b c : R) : ⁅a+b,c⁆ = ⁅a,c⁆ + ⁅b,c⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

theorem commute {a b : R} (h : Commute a b) (c : R) :
    ⁅⁅c,a⁆,b⁆ = ⁅⁅c,b⁆,a⁆ := by
  have he := cyclic c a b
  rw [Ring.lie_def a b,h.eq,sub_self,Ring.lie_def 0,zero_mul,mul_zero,sub_zero,add_zero,
    flip b c,Ring.lie_def (-⁅c,b⁆),neg_mul,mul_neg,neg_sub_neg] at he
  rw [Ring.lie_def ⁅c,b⁆]
  exact eq_neg_of_add_eq_zero_left he |>.trans (neg_sub _ _)

theorem neg_left (a b : R) : ⁅-a,b⁆ = -⁅a,b⁆ := by
  simp only [Ring.lie_def,neg_mul,mul_neg,neg_sub_neg,neg_sub]

theorem neg_right (a b : R) : ⁅a,-b⁆ = -⁅a,b⁆ := by
  simp only [Ring.lie_def,neg_mul,mul_neg,neg_sub_neg,neg_sub]

theorem zero_left (a : R) : ⁅(0:R),a⁆ = 0 := by simp [Ring.lie_def]

theorem zero_right (a : R) : ⁅a,(0:R)⁆ = 0 := by simp [Ring.lie_def]

theorem self (a : R) : ⁅a,a⁆ = 0 := by simp [Ring.lie_def]

variable [Algebra ℝ R]

theorem smul_left (t : ℝ) (a b : R) : ⁅t • a,b⁆ = t • ⁅a,b⁆ := by
  rw [Ring.lie_def,Ring.lie_def,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem smul_right (t : ℝ) (a b : R) : ⁅a,t • b⁆ = t • ⁅a,b⁆ := by
  rw [Ring.lie_def,Ring.lie_def,smul_mul_assoc,mul_smul_comm,smul_sub]

end Bracket
end
end PolarHeat
