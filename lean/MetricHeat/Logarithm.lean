/-
A smooth local inverse of the ambient exponential. For group elements
near the identity its values are skew-Hermitian and traceless. Both
claims use local injectivity, first for matrices and then for scalars.
-/
import FirstFoot.GeometricIntrinsic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

section LocalInverse
open NormedSpace
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem exp_smooth : ContDiff ℝ ∞ (exp : A → A) :=
  contDiff_iff_contDiffAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt

theorem exp_strict :
    HasStrictFDerivAt exp ((ContinuousLinearEquiv.refl ℝ A) : A →L[ℝ] A) 0 :=
  hasStrictFDerivAt_exp_zero

def logarithm (x : A) := (exp_strict (A := A)).localInverse _ _ _ x

theorem log_near_zero : ∀ᶠ x : A in 𝓝 0, logarithm (exp x) = x :=
  exp_strict.eventually_left_inverse

theorem exp_near_one : ∀ᶠ x : A in 𝓝 1, exp (logarithm x) = x := by
  simpa only [logarithm,exp_zero] using (exp_strict (A := A)).eventually_right_inverse

theorem log_one : logarithm (1 : A) = 0 := by
  simpa only [exp_zero] using (log_near_zero (A := A)).self_of_nhds

theorem log_smooth : ContDiffAt ℝ ∞ (logarithm : A → A) 1 := by
  have hf := (exp_smooth (A := A)).contDiffAt (x := 0)
  have h := hf.to_localInverse (f' := ContinuousLinearEquiv.refl ℝ A)
    hasFDerivAt_exp_zero (by simp)
  rw [exp_zero] at h
  exact h

end LocalInverse

theorem skew_det {X : Mat n} (hX : star X = -X) :
    (NormedSpace.exp X).det = NormedSpace.exp X.trace := by
  obtain ⟨v,U,rfl⟩ := decompose hX
  rw [Turns.trace_conj,Turns.exp_conj,det_mul,det_mul,mul_comm _ (point v).det,
    mul_assoc,← det_mul,U.property.2,det_one,mul_one,det_point]
  rw [generator,trace_diagonal,← Finset.sum_mul,← Complex.ofReal_sum,phase,Complex.exp_eq_exp_ℂ]

theorem small_skew : ∀ᶠ X : Mat n in 𝓝 0,
    NormedSpace.exp X ∈ unitary (Mat n) → star X = -X := by
  have h : Tendsto (fun X : Mat n => star X) (𝓝 0) (𝓝 0) :=
    (by simpa using (continuous_star.continuousAt (x := (0 : Mat n))).tendsto)
  have hn : Tendsto (fun X : Mat n => -X) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : Mat n))).tendsto
  filter_upwards [h.eventually log_near_zero,hn.eventually log_near_zero] with X h1 h2 hu
  have he : NormedSpace.exp (star X) = NormedSpace.exp (-X) := by
    rw [Matrix.exp_neg,Matrix.inv_eq_left_inv hu.1,star_eq_conjTranspose,
      Matrix.exp_conjTranspose,star_eq_conjTranspose]
  exact h1.symm.trans ((congrArg logarithm he).trans h2)

theorem log_tangent : ∀ᶠ M : Mat n in 𝓝 1,
    M ∈ specialUnitaryGroup (Fin n) ℂ → Tangent (logarithm M) := by
  have h : Tendsto (logarithm : Mat n → Mat n) (𝓝 1) (𝓝 0) := by
    simpa only [log_one] using (log_smooth (A := Mat n)).continuousAt.tendsto
  have ht : Tendsto (fun X : Mat n => X.trace) (𝓝 0) (𝓝 0) := by
    change Tendsto (traceLinearMap (Fin n) ℝ ℂ) (𝓝 0) (𝓝 0)
    simpa only [map_zero] using
      ((traceLinearMap (Fin n) ℝ ℂ).continuous_of_finiteDimensional.continuousAt
        (x := 0)).tendsto
  filter_upwards [exp_near_one,h.eventually small_skew,
    (ht.comp h).eventually log_near_zero] with M he hs hk hM
  obtain ⟨hu,hd⟩ := mem_specialUnitaryGroup_iff.mp hM
  have hX := hs (he.symm ▸ hu)
  refine ⟨hX,?_⟩
  have h1 := skew_det hX
  rw [he,hd] at h1
  exact hk.symm.trans ((congrArg logarithm h1.symm).trans log_one)

end
end HeatKernel.FirstFoot.MetricHeat
