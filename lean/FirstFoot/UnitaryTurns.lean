/-
Matrix logarithms in turns. A nonzero permutation term in the determinant
of the change of basis matches the eigenvalues, including all multiplicities.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Matrix Finset Complex
open scoped ComplexConjugate

namespace HeatKernel.FirstFoot.Turns
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ} {u v : Fin n → ℝ}

def phase (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * I : ℂ))

def point (u : Fin n → ℝ) : Mat n := diagonal (phase ∘ u)

def generator (u : Fin n → ℝ) : Mat n :=
  diagonal fun i => (u i : ℂ) * (2 * Real.pi * I)

def cost (X : Mat n) : ℝ := (-(X*X).trace).re

theorem nonzero_period : (2 * Real.pi * I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem same_phase {x y : ℝ} :
    phase y = phase x ↔ ∃ k : ℤ, y = x + k := by
  unfold phase
  rw [exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,ofReal_injective ?_⟩
    rw [ofReal_add,ofReal_intCast]
    exact mul_right_cancel₀ nonzero_period (by rw [add_mul]; exact h)
  · rintro ⟨k,rfl⟩
    exact ⟨k,by rw [ofReal_add,ofReal_intCast,add_mul]⟩

theorem exponential (u : Fin n → ℝ) :
    NormedSpace.exp (generator u) = point u := by
  rw [generator,Matrix.exp_diagonal,Pi.exp_def,point]
  simp only [Function.comp_def,phase,Complex.exp_eq_exp_ℂ]

theorem generator_smul (s : ℝ) (u : Fin n → ℝ) :
    generator (s • u) = s • generator u := by
  rw [generator,generator,← diagonal_smul]
  congr 1
  funext i
  simp [mul_assoc,Complex.real_smul]

theorem skew (u : Fin n → ℝ) : star (generator u) = -generator u := by
  rw [generator,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_neg]
  congr 1
  funext i
  simp

theorem traceless : (generator u).trace = 0 ↔ (∑ i, u i) = 0 := by
  rw [generator,trace_diagonal,← Finset.sum_mul,← ofReal_sum,mul_eq_zero]
  rw [or_iff_left nonzero_period,ofReal_eq_zero]

theorem square_cost (u : Fin n → ℝ) :
    cost (generator u) = (2*Real.pi)^2 * ∑ i, (u i)^2 := by
  rw [cost,generator,diagonal_mul_diagonal,trace_diagonal,← Finset.sum_neg_distrib,
    Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem point_special (hu : (∑ i, u i) = 0) :
    point u ∈ specialUnitaryGroup (Fin n) ℂ := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff,point]
  constructor
  · rw [star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    simp only [Function.comp_apply,Pi.star_apply,phase,star_def,← Complex.exp_conj,
      ← Complex.exp_add]
    simp [map_ofNat]
  · rw [det_diagonal]
    simp only [Function.comp_apply,phase,← Complex.exp_sum,← Finset.sum_mul,← ofReal_sum,hu]
    simp

theorem point_add (u v : Fin n → ℝ) : point (u+v) = point u * point v := by
  rw [point,point,point,diagonal_mul_diagonal]
  congr 1
  funext i
  simp [phase, add_mul, Complex.exp_add]

theorem match_entry {U : Mat n} (h : point u * U = U * point v)
    {i j : Fin n} (hij : U i j ≠ 0) : phase (v j) = phase (u i) := by
  have hh := congrArg (fun A : Mat n => A i j) h
  change (point u * U) i j = (U * point v) i j at hh
  rw [point,point,diagonal_mul,mul_diagonal,mul_comm] at hh
  exact (mul_left_cancel₀ hij hh).symm

theorem matched (U : Mat n) (hu : IsUnit U) (h : point u * U = U * point v) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, phase (v (p i)) = phase (u i) := by
  have hd := ((Matrix.isUnit_iff_isUnit_det U).mp hu).ne_zero
  rw [Matrix.det_apply'] at hd
  obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have ht := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hp)
  refine ⟨p.symm, fun i => match_entry h ?_⟩
  simpa using ht (p.symm i) (mem_univ _)

theorem integral_shifts (hu : (∑ i, u i) = 0) (hv : (∑ i, v i) = 0)
    (h : ∀ i, phase (v i) = phase (u i)) :
    ∃ k : Fin n → ℤ, (∑ i, k i) = 0 ∧ ∀ i, v i = u i + k i := by
  choose k hk using fun i => same_phase.mp (h i)
  refine ⟨k,?_,hk⟩
  have hsum : ∑ i, (k i : ℝ) = 0 := by
    simp only [hk,Finset.sum_add_distrib,hu,zero_add] at hv
    exact hv
  exact_mod_cast hsum

theorem decompose {X : Mat n} (hx : star X = -X) :
    ∃ (v : Fin n → ℝ) (U : unitary (Mat n)),
      X = (U : Mat n) * generator v * star (U : Mat n) := by
  let H := (-I) • X
  have hh : H.IsHermitian := by
    change star ((-I) • X) = (-I) • X
    rw [star_smul,hx]
    simp
  let v := fun i => hh.eigenvalues i / (2*Real.pi)
  refine ⟨v,hh.eigenvectorUnitary,?_⟩
  have h1 : I • H = X := by
    rw [show H = (-I) • X from rfl,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]
  have h2 : I • diagonal (RCLike.ofReal ∘ hh.eigenvalues) = generator v := by
    rw [generator,← diagonal_smul]
    congr 1
    funext i
    change I * (hh.eigenvalues i : ℂ) = (v i : ℂ) * _
    simp only [v,ofReal_div,ofReal_mul,ofReal_ofNat]
    rw [← mul_assoc,div_mul_cancel₀ _ (mul_ne_zero two_ne_zero
      (ofReal_ne_zero.mpr Real.pi_ne_zero)),mul_comm]
  calc
    X = I • H := h1.symm
    _ = _ := by
      conv_lhs => rw [hh.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply,← Matrix.smul_mul,
        ← Matrix.mul_smul,h2]

theorem trace_conj (U : unitary (Mat n)) (X : Mat n) :
    ((U : Mat n) * X * star (U : Mat n)).trace = X.trace := by
  rw [Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]

theorem cost_conj (U : unitary (Mat n)) (X : Mat n) :
    cost ((U : Mat n) * X * star (U : Mat n)) = cost X := by
  have h : (U : Mat n) * X * star (U : Mat n) * ((U : Mat n) * X * star (U : Mat n)) =
      (U : Mat n) * (X*X) * star (U : Mat n) := by
    simp only [← mul_assoc]
    rw [mul_assoc _ (star (U : Mat n)) (U : Mat n),Unitary.coe_star_mul_self,mul_one]
  rw [cost,cost,h,trace_conj]

theorem exp_conj (U : unitary (Mat n)) (v : Fin n → ℝ) :
    NormedSpace.exp ((U : Mat n) * generator v * star (U : Mat n)) =
      (U : Mat n) * point v * star (U : Mat n) := by
  rw [← exponential]
  exact Matrix.exp_units_conj (Unitary.toUnits U) (generator v)

theorem resolve {X : Mat n} (hx : star X = -X) (ht : X.trace = 0)
    (he : NormedSpace.exp X = point u) :
    ∃ (v : Fin n → ℝ) (U : unitary (Mat n)), (∑ i, v i) = 0 ∧
      X = (U : Mat n) * generator v * star (U : Mat n) ∧
      point u * (U : Mat n) = (U : Mat n) * point v := by
  obtain ⟨v,U,rfl⟩ := decompose hx
  rw [trace_conj,traceless] at ht
  refine ⟨v,U,ht,rfl,?_⟩
  rw [← he,exp_conj,mul_assoc _ (star (U : Mat n)) (U : Mat n),
    Unitary.coe_star_mul_self,mul_one]

theorem one_parameter (hu : (∑ i, u i) = 0) :
    let γ := fun s : ℝ => NormedSpace.exp (s • generator u)
    γ 0 = 1 ∧ (∀ s, γ s ∈ specialUnitaryGroup (Fin n) ℂ) ∧
      ∀ r s, γ (r+s) = γ r * γ s := by
  simp only [← generator_smul,exponential]
  refine ⟨?_,fun s => point_special ?_,fun r s => ?_⟩
  · rw [zero_smul,point,← diagonal_one]
    congr 1
    funext i
    simp [phase]
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hu,mul_zero]
  · rw [add_smul,point_add]

end
end HeatKernel.FirstFoot.Turns
