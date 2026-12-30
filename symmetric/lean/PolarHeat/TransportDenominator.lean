/-
Clearing denominators in a polynomial test of the rational-part criterion in Section 12.
-/
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.Algebraic.Integral

open Filter Finset Polynomial
open scoped Topology Nat

namespace PolarHeat.RationalTest
noncomputable section

variable {K : Type} [Field K] [CharZero K] {a b : K} {n d : ℕ} {p : ℤ[X]}

omit [CharZero K] in
theorem clear_eval (hd : IsIntegral ℤ ((d:K)*a)) (h : p.natDegree ≤ n) :
    IsIntegral ℤ ((d:K)^n * aeval a p) := by
  rw [aeval_eq_sum_range,mul_sum]
  apply IsIntegral.sum
  intro i hi
  have hn : i ≤ n := le_trans (Nat.le_of_lt_succ (mem_range.mp hi)) h
  have ht : IsIntegral ℤ (d:K) := by exact_mod_cast (isIntegral_intCast (B := K) d)
  convert! ((ht.pow (n-i)).mul (isIntegral_intCast (B := K) (p.coeff i))).mul (hd.pow i) using 1
  rw [mul_pow,zsmul_eq_mul,show (d:K)^n = d^(n-i : ℕ)*(d:K)^i by
    rw [← pow_add,Nat.sub_add_cancel hn]]
  ring

end
end PolarHeat.RationalTest
