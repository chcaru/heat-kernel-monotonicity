/-
The normalized coefficient curve is an admissible deformation, with its actual turn derivative.
-/
import FirstFoot.GaussProduct
import FirstFoot.WindingDerivative

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

variable {m σ : ℕ} {t y : ℝ} {P : Coeff}

theorem normal_value (A : Series) (c y x h : ℝ) (hn : A.f (y+h) 0 ≠ 0) :
    A.f (y+h) 0*exp ((y+h+1)*x)*value c (A.normal y h) x =
      exp ((y+h+1)*x)*value c (A.f (y+h)) x := by
  rw [Series.normal,value_scale]
  field_simp

theorem make_turn (m σ : ℕ) (ht : 0 < t) (c y : ℝ)
    (hn : (coefficients m 1 σ ht c).f y 0 ≠ 0)
    (hp : (coefficients m 1 σ ht c).normal y 0 = P) :
    ∃ A : Deformation P,
      Turn (bank m σ y 2) t y c A ∧ A.values = (coefficients m 1 σ ht c).normal y := by
  let U := coefficients m 1 σ ht c
  obtain ⟨A,ha⟩ := U.deformation y hn hp
  have hg : U.f (y+0) 0 ≠ 0 := by simpa only [add_zero] using hn
  have he := U.shifted y 0 0
  refine ⟨A,⟨fun h => U.f (y+h) 0,_,hg,he,?_,?_⟩,ha⟩
  · intro x
    rw [strip_turn,coefficient_value m 1 σ ht c,Nat.cast_one,one_mul,← hp]
    have hh := normal_value U c y x 0 hg
    rw [add_zero] at hh
    simp only [add_zero]
    exact hh.symm
  intro x
  apply (tangent m σ y x ht).congr_of_eventuallyEq
  filter_upwards [he.continuousAt.eventually_ne hg] with h hh
  rw [ha,coefficient_value m 1 σ ht c,Nat.cast_one,one_mul]
  exact normal_value U c y x h hh

/-- The coefficients of the middle determinant at power j+1,
including its parity convention but before positive normalization. -/
def middle (m : ℕ) (ht : 0 < t) (y : ℝ) : Coeff := (coefficients m 1 m ht 0).f y

def weights (m : ℕ) (ht : 0 < t) (y x : ℝ) : Coeff :=
  (middle m ht y 0)⁻¹ • stretch x (middle m ht y)

def tauAt (m : ℕ) (ht : 0 < t) (D x h : ℝ) := stein (weights m ht (D+h) x)

def tau (m : ℕ) (ht : 0 < t) (x h : ℝ) := tauAt m ht (foot (m+1)) x h

theorem actual_weights (m : ℕ) (ht : 0 < t) (c y x h : ℝ) :
    atRadius (x-c) ((coefficients m 1 (m+1) ht c).normal y h) =
      weights m ht (y+h) x := by
  rw [Series.normal,bound_smul,coefficient_flip,coefficient_tilt m 1 m ht c]
  funext j
  simp only [weights,middle,atRadius,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,twist,stretch,
    Int.natAbs_zero,Int.cast_zero,zero_mul,exp_zero,pow_zero,one_mul,inv_neg]
  have hs : exp (j*(x-c))*exp (j*c) = exp (j*x) := by rw [← exp_add]; congr 1; ring
  have hw : (-1:ℝ)^j.natAbs * (-1)^j.natAbs = 1 := by rw [← mul_pow]; norm_num
  rw [← hs]
  linear_combination
    (exp (j*(x-c)) * exp (j*c) * ((coefficients m 1 m ht 0).f (y+h) 0)⁻¹ *
      (coefficients m 1 m ht 0).f (y+h) j) * hw

end Gaussian

end
end HeatKernel.FirstFoot
