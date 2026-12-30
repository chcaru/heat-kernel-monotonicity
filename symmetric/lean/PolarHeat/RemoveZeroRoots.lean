/-
Choosing integer annihilators with nonzero constant term for the exponents in the rational-part test.
-/
import PolarHeat.IntegralFixedValue

open Filter Finset Polynomial
open scoped Topology Nat

namespace PolarHeat.RationalTest
noncomputable section

variable {K : Type} [Field K] [CharZero K] {a b : K} {n d : ℕ} {p : ℤ[X]}

omit [CharZero K] in
lemma remove_zero {p : ℤ[X]} (ha : a ≠ 0) (hp : p ≠ 0) (h : aeval a p = 0) :
    ∃ f : ℤ[X], f.eval 0 ≠ 0 ∧ aeval a f = 0 := by
  by_cases hh : p.coeff 0 = 0
  · obtain ⟨g,he⟩ := X_dvd_iff.mpr hh
    have hg : g ≠ 0 := by intro hz; simp [hz] at he;exact hp he
    rw [he,map_mul,aeval_X] at h
    have hd : g.natDegree < p.natDegree := by rw [he,natDegree_X_mul hg];omega
    exact remove_zero ha hg ((mul_eq_zero.mp h).resolve_left ha)
  exact ⟨p,by rwa [← coeff_zero_eq_eval_zero],h⟩
termination_by p.natDegree

variable [FiniteDimensional ℚ K]

lemma annihilator (ha : a ≠ 0) : ∃ p : ℤ[X], p.eval 0 ≠ 0 ∧ aeval a p = 0 := by
  have he : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ a)
  obtain ⟨p,hp,h⟩ := he
  exact remove_zero ha hp h

end
end PolarHeat.RationalTest
