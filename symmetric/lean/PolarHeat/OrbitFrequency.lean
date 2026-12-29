/-
Riesz vectors of joint eigencharacters and the frequency bound from the Dirichlet inequality.
-/
import PolarHeat.Infinitesimal
import Mathlib.Analysis.InnerProductSpace.Dual

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped ComplexConjugate
open Complex (I)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Orbit

variable (A : Orbit V E)

open scoped RealInnerProductSpace

variable {χ : V → ℂ} {a : E}

def jointSpace (χ : V → ℂ) : Submodule ℂ E :=
  ⨅ v, Module.End.eigenspace (A.generator v) (χ v)

lemma eigen (ha : a ∈ A.jointSpace χ) (v : V) :
    A.generator v a = χ v • a :=
  Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp ha v)

lemma real_eigen (ha : a ∈ A.jointSpace χ) (hn : a ≠ 0) (v : V) :
    ((χ v).re : ℂ) = χ v := by
  have h := A.symmetric v a a
  rw [A.eigen ha v,inner_smul_left,inner_smul_right] at h
  exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ (fun e => hn (inner_self_eq_zero.mp e)) h)

lemma imaginary (ha : a ∈ A.jointSpace χ) (v : V) :
    A.tangent v a = (I * χ v) • a := by
  rw [mul_smul,← A.eigen ha v,generator,LinearMap.smul_apply,smul_smul,
    mul_neg,Complex.I_mul_I,neg_neg,one_smul]

variable [FiniteDimensional ℝ V]

def frequency (a : E) : V :=
  (InnerProductSpace.toDual ℝ V).symm
    ((‖a‖ ^ 2)⁻¹ • (Complex.imCLM.comp (((innerSL ℂ a).restrictScalars ℝ).comp (A.velocity a))))

lemma read_frequency (ha : a ∈ A.jointSpace χ) (hn : a ≠ 0) (v : V) :
    ⟪A.frequency a,v⟫ = (χ v).re := by
  rw [frequency,InnerProductSpace.toDual_symm_apply]
  change (‖a‖ ^ 2)⁻¹ * (inner ℂ a (A.tangent v a)).im = _
  rw [A.imaginary ha v,inner_smul_right,inner_self_eq_norm_sq_to_K]
  have he : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
  change (‖a‖^2)⁻¹ * (I * χ v * ((‖a‖ : ℂ)^2)).im = _
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,mul_zero,zero_add,one_mul,zero_mul]
  rw [mul_left_comm,inv_mul_cancel₀ he,mul_one]

lemma eigen_direction (ha : a ∈ A.jointSpace χ) (v : V) :
    A.tangent v a = (I * (⟪A.frequency a,v⟫ : ℂ)) • a := by
  by_cases hn : a = 0
  · simp [hn]
  rw [A.read_frequency ha hn,A.real_eigen ha hn,A.imaginary ha]

def Energy (r : ℝ) : Prop :=
  ∀ v : V, ∀ a : E, ‖A.tangent v a‖ ^ 2 ≤ r * ‖v‖ ^ 2 * ‖a‖ ^ 2

lemma freq_bound {r : ℝ} (hr : 0 ≤ r) (he : A.Energy r) (ha : a ∈ A.jointSpace χ) :
    ‖A.frequency a‖ ^ 2 ≤ r := by
  by_cases hz : a = 0
  · simpa [hz,frequency] using hr
  by_cases hn : A.frequency a = 0
  · simpa [hn] using hr
  have h := he (A.frequency a) a
  rw [A.eigen_direction ha,real_inner_self_eq_norm_sq,norm_smul,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),one_mul,mul_pow,pow_two (‖_‖ ^ 2)] at h
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right h
    (pow_pos (norm_pos_iff.mpr hz) 2)) (pow_pos (norm_pos_iff.mpr hn) 2)

end Orbit
end
end PolarHeat
