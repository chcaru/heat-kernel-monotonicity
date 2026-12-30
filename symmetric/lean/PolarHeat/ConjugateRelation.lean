/-
Taking the product over conjugates and isolating the terms with zero exponent.
-/
import PolarHeat.ConjugateSubsets
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart

open Filter Finset Polynomial
open scoped Topology Nat

namespace PolarHeat.RationalTest
noncomputable section

variable {K : Type} [Field K] [CharZero K] {a b : K} {n d : ℕ} {p : ℤ[X]}

open scoped Classical
variable [FiniteDimensional ℚ K] (a : K) (j : K →ₐ[ℚ] ℂ)

theorem relation (he : Complex.exp (j a) = -1) :
    ∑ s ∈ active a, Complex.exp (j (subsum a s)) = -(zeros a:ℂ) := by
  have hp : (∏ σ : K ≃ₐ[ℚ] K, (Complex.exp (j (σ a))+1)) = 0 := by
    refine prod_eq_zero (mem_univ 1) ?_
    change Complex.exp (j a) + 1 = 0
    simp [he]
  rw [prod_add_one,powerset_univ] at hp
  have ht : ∑ s : Index K, Complex.exp (j (subsum a s)) = 0 := by
    simpa only [subsum,map_sum,Complex.exp_sum] using! hp
  let F := fun s => Complex.exp (j (subsum a s))
  have hz : (∑ s ∈ univ.filter (fun s => subsum a s = 0), F s) = (zeros a:ℂ) := by
    rw [sum_congr rfl (g := fun _ => (1 : ℂ)) fun s hs => by simp [F,(mem_filter.mp hs).2],
      sum_const,nsmul_eq_mul,mul_one]
    rfl
  have h := sum_filter_add_sum_filter_not univ (fun s => subsum a s = 0) F
  rw [hz] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm];exact h.trans ht)

end
end PolarHeat.RationalTest
