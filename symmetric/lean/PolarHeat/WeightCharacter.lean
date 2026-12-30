/-
The period and conjugation identities of a single complex frequency.
-/
import PolarHeat.ExponentialOrbits

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

lemma exponential_add (u x z : V) :
    exponential u (x+z) = exponential u x * exponential u z := by
  simp only [exponential,inner_add_right,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma exponential_sub (u v z : V) :
    exponential (u-v) z = exponential u z * star (exponential v z) := by
  change _ = _ * starRingEnd ℂ _
  rw [exponential,exponential,exponential,← Complex.exp_conj,← Complex.exp_add]
  rw [inner_sub_left,mul_sub,Complex.ofReal_sub,map_mul,Complex.conj_ofReal,
    Complex.conj_I,sub_mul,mul_neg,sub_eq_add_neg]

lemma exponential_diag (v z : V) :
    exponential v z * star (exponential v z) = 1 := by
  rw [← exponential_sub,sub_self]
  simp [exponential]

lemma exponential_eq_one : exponential u z = 1 ↔ ∃ k : ℤ, ⟪z,u⟫ = k := by
  rw [exponential,Complex.exp_eq_one_iff,real_inner_comm]
  refine exists_congr fun k => ?_
  have he : (2 * π * ⟪z,u⟫ : ℝ) * Complex.I =
      (⟪z,u⟫:ℂ) * (2 * π * Complex.I) := by push_cast;ring
  have hn : (2 * π * Complex.I : ℂ) ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [he,mul_left_inj' hn,← Complex.ofReal_intCast,Complex.ofReal_inj]

end
end PolarHeat.Harmonic
