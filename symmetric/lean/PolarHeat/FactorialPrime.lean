/-
Choosing a prime so large that the cleared factorial error is strictly below one.
-/
import PolarHeat.TransportDenominator
import Mathlib.Analysis.SpecificLimits.Normed

open Filter Finset Polynomial
open scoped Topology Nat

namespace PolarHeat.RationalTest
noncomputable section

variable {K : Type} [Field K] [CharZero K] {a b : K} {n d : ℕ} {p : ℤ[X]}

lemma shifted_factorial (c : ℝ) :
    Tendsto (fun n : ℕ => c^n / ((n-1).factorial:ℝ)) atTop (𝓝 0) := by
  have h := ((Real.summable_pow_div_factorial c).tendsto_atTop_zero.comp
    (tendsto_sub_atTop_nat 1)).mul_const c
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply,div_mul_eq_mul_div,← pow_succ,Nat.sub_add_cancel hn]

theorem large_prime (b D z t M : ℕ) (c : ℝ) :
    ∃ p : ℕ, p.Prime ∧ t < p ∧ b < p ∧ z < p ∧
      (b:ℝ)^(p*D) * (M * (c^p / ((p-1).factorial:ℝ))) < 1 := by
  have h := (shifted_factorial ((b:ℝ)^D*c)).const_mul (M:ℝ)
  rw [mul_zero] at h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (N+t+b+z+1)
  refine ⟨p,hq,by omega,by omega,by omega,?_⟩
  have hu := hN p (by omega)
  rw [mul_pow,← pow_mul,Nat.mul_comm D p] at hu
  convert! hu using 1
  ring

end
end PolarHeat.RationalTest
