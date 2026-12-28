/-
Polynomial tests of the power sums satisfy the matrix integration
formula. The additional Schur factor makes the induction close.
-/
import ClassicalGroups.Transfer

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

open MeasureTheory

open MvPolynomial

theorem polynomial_schur (p : MvPolynomial (Fin M.r) ℝ) (K : Fin M.r → ℕ) :
    M.Match (fun x => eval (sums M.r x) p * schur K x) := by
  induction p using MvPolynomial.induction_on generalizing K with
  | C c =>
    simp only [eval_C]
    exact (M.match_schur K).smul _
  | add p q ih jh =>
    simp only [map_add,add_mul]
    exact (ih K).add (jh K)
  | mul_X p i ih =>
    have he (x : Coord M.r) : eval (sums M.r x) (p * X i) * schur K x =
        ∑ j, eval (sums M.r x) p * schur (raiseIndex K (i.val+1) j) x := by
      rw [map_mul,eval_X,mul_assoc,mul_comm (sums M.r x i),← mul_sum,← schur_power]
      rfl
    simp_rw [he]
    exact match_sum _ _ fun j _ => ih _

theorem match_polynomial (p : MvPolynomial (Fin M.r) ℝ) :
    M.Match (fun x => eval (sums M.r x) p) := by
  simpa [schur_unit] using M.polynomial_schur p Fin.val
end Model

end Polar
end
end HeatKernel.ClassicalGroups
