/-
An algebraic integer fixed by all automorphisms of the finite normal extension is an ordinary integer.
-/
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import PolarHeat.TransportDenominator
import Mathlib.FieldTheory.Galois.Basic

open Filter Finset Polynomial
open scoped Topology Nat

namespace PolarHeat.RationalTest
noncomputable section

variable {K : Type} [Field K] [CharZero K] {a b : K} {n d : ℕ} {p : ℤ[X]}

variable [FiniteDimensional ℚ K] [IsGalois ℚ K]

theorem fixed_integer (ha : IsIntegral ℤ a) (hf : ∀ σ : K ≃ₐ[ℚ] K, σ a = a) :
    ∃ m : ℤ, a = m := by
  obtain ⟨x,hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) a).mpr hf
  rw [← hx] at ha ⊢
  have hh := (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp ha
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hh
  exact ⟨m,by rw [← hm];simp⟩

omit [IsGalois ℚ K] in
theorem denominator (x : K) : ∃ b : ℕ, 0 < b ∧ IsIntegral ℤ ((b:K)*x) := by
  have he : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ x)
  obtain ⟨d,hd,hi⟩ := he.exists_integral_multiple
  refine ⟨d.natAbs,Int.natAbs_pos.mpr hd,?_⟩
  rw [zsmul_eq_mul] at hi
  rcases le_total 0 d with h|h
  · rwa [← Int.cast_natCast,Int.natAbs_of_nonneg h]
  rw [← Int.cast_natCast,← Int.natAbs_neg d,Int.natAbs_of_nonneg (neg_nonneg.mpr h),
    Int.cast_neg,neg_mul]
  exact hi.neg

end
end PolarHeat.RationalTest
