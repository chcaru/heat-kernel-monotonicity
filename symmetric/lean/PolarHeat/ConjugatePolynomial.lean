/-
The scaled sum of the integer test polynomial over the nonzero exponents is integral and invariant.
-/
import PolarHeat.ConjugateSubsets

open Filter Finset Polynomial
open scoped Topology Nat

namespace PolarHeat.RationalTest
noncomputable section

variable {K : Type} [Field K] [CharZero K] {a b : K} {n d : ℕ} {p : ℤ[X]}

open scoped Classical
variable [FiniteDimensional ℚ K] (a : K) (j : K →ₐ[ℚ] ℂ)

lemma fixed_eval (τ : K ≃ₐ[ℚ] K) (p : ℤ[X]) :
    τ (∑ s ∈ active a, aeval (subsum a s) p) = ∑ s ∈ active a, aeval (subsum a s) p := by
  rw [map_sum]
  apply sum_equiv (Equiv.mulLeft τ).finsetCongr (active_stable a τ)
  intro s _
  rw [translate]
  exact (aeval_algHom_apply (τ.restrictScalars ℤ) (subsum a s) p).symm

omit [FiniteDimensional ℚ K] in
lemma integral_subsum (hd : IsIntegral ℤ ((d:K)*a)) (s : Index K) :
    IsIntegral ℤ ((d:K)*subsum a s) := by
  rw [subsum,mul_sum]
  refine IsIntegral.sum _ fun σ _ => ?_
  simpa only [map_mul,map_natCast] using! hd.map σ

theorem integral_value [IsGalois ℚ K] (hd : IsIntegral ℤ ((d:K)*a)) (hn : p.natDegree ≤ n) :
    ∃ m : ℤ, (d:ℂ)^n * (∑ s ∈ active a, aeval (j (subsum a s)) p) = m := by
  have hi : IsIntegral ℤ ((d:K)^n * ∑ s ∈ active a, aeval (subsum a s) p) := by
    rw [mul_sum]
    exact IsIntegral.sum _ fun s _ => clear_eval (integral_subsum a hd s) hn
  obtain ⟨m,hm⟩ := fixed_integer hi (by intro σ; rw [map_mul,map_pow,map_natCast,fixed_eval])
  refine ⟨m,?_⟩
  have he := congrArg j hm
  rw [map_mul,map_pow,map_natCast,map_sum,map_intCast] at he
  rw [← he]
  congr 1
  exact sum_congr rfl fun s _ => aeval_algHom_apply (j.restrictScalars ℤ) (subsum a s) p

end
end PolarHeat.RationalTest
