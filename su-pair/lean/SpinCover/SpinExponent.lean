/-
Integrate the commutator to the two compatible orthogonal exponentials.
-/
import SpinCover.SpinBracket

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

open NormedSpace

theorem variation {A B : Type} [NormedRing A] [NormedRing B]
    [NormedAlgebra ℝ A] [NormedAlgebra ℝ B] [CompleteSpace A] [CompleteSpace B]
    (X : A) (Y : B) (P : A →L[ℝ] B) (h : ∀ M, P (X*M) = Y * P M - P M * Y) (s : ℝ) :
    NormedSpace.exp (s • Y) * P 1 = P (NormedSpace.exp (s • X)) * NormedSpace.exp (s • Y) := by
  let f (t : ℝ) := P (NormedSpace.exp (t • X)) * NormedSpace.exp (t • Y)
  have hh (t : ℝ) : HasDerivAt f (Y * f t) t := by
    have hp := P.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' X t)
    have hk := hp.fun_mul (hasDerivAt_exp_smul_const' Y t)
    simp only [Function.comp_apply,h,sub_mul,mul_assoc,sub_add_cancel] at hk
    exact hk
  let g (t : ℝ) := NormedSpace.exp (t • -Y) * f t
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have h' := (hasDerivAt_exp_smul_const (-Y) t).fun_mul (hh t)
    rw [mul_neg,neg_mul,mul_assoc,neg_add_cancel] at h'
    exact h'
  have k := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) 0 s
  simp only [g,f,zero_smul,NormedSpace.exp_zero,one_mul,mul_one,smul_neg,neg_zero] at k
  letI : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  rw [k,← mul_assoc,← exp_add_of_commute (Commute.refl _).neg_right,
    add_neg_cancel,NormedSpace.exp_zero,one_mul]

theorem vector_exp (X : Tangent n) (x : Plane n) (s : ℝ) :
    NormedSpace.exp (s • velocity X) * gamma x =
      gamma (NormedSpace.exp (s • X.val) x) * NormedSpace.exp (s • velocity X) := by
  let A := ((gamma (n:=n)).toContinuousLinearMap.comp
    (ContinuousLinearMap.apply ℂ (Plane n) x)).restrictScalars ℝ
  have h (M : Op (Plane n)) : A (X.val*M) = velocity X * A M - A M * velocity X :=
    (vector_action X (M x)).symm
  have k := variation X.val (velocity X) A h s
  change NormedSpace.exp (s • velocity X) * gamma ((1 : Op (Plane n)) x) = _ at k
  rw [one_apply_eq_self] at k
  exact k
end
end HeatKernel.Spin
