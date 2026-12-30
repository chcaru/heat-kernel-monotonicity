/-
Transcendence of pi for the nonvanishing test with rational angles and coefficients.
-/
import PolarHeat.ExcludeExponentialMinusOne
import Mathlib.Analysis.Complex.Polynomial.Basic

open Filter Finset Polynomial
open scoped Topology Nat

namespace PolarHeat.RationalTest
noncomputable section

variable {K : Type} [Field K] [CharZero K] {a b : K} {n d : ℕ} {p : ℤ[X]}

theorem exp_not_neg_one {x : ℂ} (hx : IsAlgebraic ℚ x) : Complex.exp x ≠ -1 := by
  let f := minpoly ℚ x
  let E := IntermediateField.adjoin ℚ (f.rootSet ℂ)
  haveI : IsSplittingField ℚ E f :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI : FiniteDimensional ℚ E := IsSplittingField.finiteDimensional E f
  haveI : IsGalois ℚ E :=
    IsGalois.of_separable_splitting_field (p := f) (minpoly.irreducible hx.isIntegral).separable
  have he : x ∈ E := IntermediateField.subset_adjoin ℚ _
    (mem_rootSet.mpr ⟨minpoly.ne_zero hx.isIntegral,minpoly.aeval ℚ x⟩)
  exact exp_ne (⟨x,he⟩ : E) E.val

lemma imaginary : IsAlgebraic ℚ Complex.I := by
  refine ⟨X^2+1,?_,by simp [Complex.I_sq]⟩
  intro he
  have hu := congrArg (Polynomial.eval (0:ℚ)) he
  norm_num at hu

theorem pi_transcendental : Transcendental ℚ Real.pi := by
  intro hp
  have hc : IsAlgebraic ℚ (Real.pi:ℂ) := hp.algebraMap (A := ℂ)
  exact exp_not_neg_one (hc.mul imaginary) Complex.exp_pi_mul_I

end
end PolarHeat.RationalTest
