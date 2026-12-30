/-
The summed and scaled approximation error has norm at least one.
-/
import PolarHeat.NonzeroPrimeResidual

open Filter Finset Polynomial
open scoped Topology Nat

namespace PolarHeat.RationalTest
noncomputable section

variable {K : Type} [Field K] [CharZero K] {a b : K} {n d : ℕ} {p : ℤ[X]}

theorem integer_lower {α : Type} {s : Finset α} {b z p D : ℕ} {n m : ℤ}
    {F G : α → ℂ} (hF : ∑ i ∈ s, F i = -(z:ℂ)) (hG : (b:ℂ)^D * (∑ i ∈ s, G i) = m)
    (h : (b:ℤ)^D * n * z + p*m ≠ 0) :
    1 ≤ ‖(b:ℂ)^D * (∑ i ∈ s, (n • F i - p • G i))‖ := by
  have he : (b:ℂ)^D * (∑ i ∈ s, (n • F i - p • G i)) =
      -(((b:ℤ)^D * n * z + p*m : ℤ):ℂ) := by
    simp only [sum_sub_distrib,zsmul_eq_mul,nsmul_eq_mul,← mul_sum,hF]
    push_cast
    rw [← hG]
    ring
  rw [he,norm_neg,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs h

theorem error_upper {α : Type} {s : Finset α} {b D : ℕ} {F : α → ℂ} {u : ℝ}
    (h : ∀ i ∈ s, ‖F i‖ ≤ u) :
    ‖(b:ℂ)^D * (∑ i ∈ s, F i)‖ ≤ (b:ℝ)^D * (s.card * u) := by
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sum_le s F).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

end
end PolarHeat.RationalTest
