/-
Convergence of powers of any differentiable arc through the identity via the inverse function theorem in a Banach algebra.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open Filter NormedSpace
open scoped Topology ContDiff

namespace PolarHeat.MatrixFlow
noncomputable section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

theorem inverse_exp :
    ∃ L : R → R, L 1 = 0 ∧ HasFDerivAt L (1 : R →L[ℝ] R) 1 ∧
      ∀ᶠ x in 𝓝 1, exp (L x) = x := by
  have hd : HasStrictFDerivAt exp
      (ContinuousLinearEquiv.refl ℝ R).toContinuousLinearMap (0 : R) :=
    hasStrictFDerivAt_exp_zero
  rw [← exp_zero (𝔸 := R)]
  exact ⟨_,hd.localInverse_apply_image,hd.to_localInverse.hasFDerivAt,
    hd.eventually_right_inverse⟩

theorem euler {c : ℝ → R} {A : R} (hc : c 0 = 1) (hd : HasDerivAt c A 0) :
    Tendsto (fun n : ℕ => c (n:ℝ)⁻¹ ^ n) atTop (𝓝 (exp A)) := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ R
  obtain ⟨L,h0,hL,hr⟩ := inverse_exp (R := R)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] (0:ℝ)) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
      (nhdsGT_le_nhdsNE _)
  have hz : HasDerivAt (L ∘ c) A 0 := by
    rw [← hc] at hL
    exact hL.comp_hasDerivAt _ hd
  have hi := (hasDerivAt_iff_tendsto_slope_zero.mp hz).comp ht
  apply (exp_continuous.continuousAt.tendsto.comp hi).congr'
  have hc' : Tendsto (fun n : ℕ => c (n:ℝ)⁻¹) atTop (𝓝 1) := by
    rw [← hc]
    exact hd.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
  filter_upwards [hc'.eventually hr] with n hn
  simp only [Function.comp_apply,zero_add,hc,h0,sub_zero,inv_inv, Nat.cast_smul_eq_nsmul,
    exp_nsmul,hn]

end
end PolarHeat.MatrixFlow
