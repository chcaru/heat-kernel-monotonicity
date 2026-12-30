/-
The cleared error is a nonzero integer by reduction modulo the chosen prime.
-/
import PolarHeat.FactorialPrime

open Filter Finset Polynomial
open scoped Topology Nat

namespace PolarHeat.RationalTest
noncomputable section

variable {K : Type} [Field K] [CharZero K] {a b : K} {n d : ℕ} {p : ℤ[X]}

lemma not_divisor {b p : ℕ} (hb : 0 < b) (hp : b < p) : ¬(p:ℤ) ∣ (b:ℤ) := by
  rw [Int.natCast_dvd,Int.natAbs_natCast]
  exact fun he => hp.not_ge (Nat.le_of_dvd hb he)

theorem residual_ne {b z p : ℕ} (hp : p.Prime) (hb : 0 < b) (hz : 0 < z)
    (hb' : b < p) (hz' : z < p) {n : ℤ} (hn : ¬(p:ℤ) ∣ n) (D : ℕ) (m : ℤ) :
    (b:ℤ)^D * n * z + p*m ≠ 0 := by
  intro h
  have he : (p:ℤ) ∣ (b:ℤ)^D * n * z := by
    rw [eq_neg_of_add_eq_zero_left h]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  rcases Int.Prime.dvd_mul hp he with hk|hk
  · rcases Int.Prime.dvd_mul hp (Int.natCast_dvd.mpr hk) with hw|hw
    · exact not_divisor hb hb' (Int.Prime.dvd_pow' hp (Int.natCast_dvd.mpr hw))
    exact hn (Int.natCast_dvd.mpr hw)
  exact not_divisor hz hz' (Int.natCast_dvd.mpr hk)

end
end PolarHeat.RationalTest
