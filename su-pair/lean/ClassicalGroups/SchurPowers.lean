/-
Multiplication by a power sum raises a single row exponent.
This will transfer Haar integrals from alternants to all polynomials.
-/
import ClassicalGroups.CharacterMeans

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


variable {r : ℕ} (K : Fin r → ℕ) (m : ℕ)

def raiseIndex (i j : Fin r) := K j + if j = i then m else 0

theorem raise_prod (σ : Equiv.Perm (Fin r)) (x : Coord r) (i : Fin r) :
    (∏ j, x j ^ raiseIndex K m i (σ j)) = (∏ j, x j ^ K (σ j)) * x (σ.symm i)^m := by
  simp only [raiseIndex,pow_add,prod_mul_distrib]
  congr 1
  rw [prod_eq_single (σ.symm i)]
  · simp
  · intro j _ hj
    simp [mt σ.apply_eq_iff_eq_symm_apply.mp hj]
  simp

theorem schur_power (x : Coord r) :
    schur K x * pS x m = ∑ i, schur (raiseIndex K m i) x := by
  have hp : Continuous (fun y : Coord r => pS y m) := by unfold pS;fun_prop
  refine extend_distinct ((schur_continuous K).fun_mul hp)
    (continuous_finsetSum _ fun i _ => schur_continuous (raiseIndex K m i)) ?_ x
  intro y hy
  apply mul_right_cancel₀ (show delta y ≠ 0 from Matrix.det_vandermonde_ne_zero_iff.mpr hy)
  rw [mul_right_comm,schur_delta,Finset.sum_mul]
  simp only [schur_delta,Matrix.det_apply',Matrix.of_apply,raise_prod,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp only [← mul_sum,mul_assoc]
  rw [Equiv.sum_comp σ.symm (fun j => y j ^ m),pS]
end Polar
end
end HeatKernel.ClassicalGroups
