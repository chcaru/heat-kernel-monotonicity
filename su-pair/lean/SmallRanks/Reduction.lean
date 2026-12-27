/-
Conjugation by the denominator with its exact time normalization.
The polynomial identity is also valid on collision faces.
-/
import SmallRanks.Separated
import SmallRanks.Gauges

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians
open Complex (I)

variable {n : ℕ} {X : Slice n} {E : Scalar}

structure Reduction (X : Slice n) (E : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => X p.1 p.2)
  zero : ∀ x y, ∑ i, X x y i = 0
  separate : Separated X
  clear : ∃ c : ℂ, ∀ t x y, (E t x y:ℂ) = c * (exp (-t*rhoSq n):ℂ) * delta (X x y)

theorem pair_reduction : Reduction pair two := by
  refine ⟨pair_smooth,pair_zero,pair_separated,(2*I)⁻¹,?_⟩
  intro t x y
  rw [pair_delta,show rhoSq 2 = 1/2 by norm_num [rhoSq],two,
    show -t*(1/2)=-(1/2)*t by ring,Complex.ofReal_mul]
  have h : (2*I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp

theorem triple_reduction : Reduction triple three := by
  refine ⟨triple_smooth,triple_zero,triple_separated,((2*I)^3)⁻¹,?_⟩
  intro t x y
  rw [triple_delta,show rhoSq 3 = 2 by norm_num [rhoSq],three,
    show -t*2=-2*t by ring,Complex.ofReal_mul]
  have h : (2*I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp

theorem Reduction.heat_mode (h : Reduction X E) (hn : 0 < n) (c : ℂ) (p : Fin n → ℤ) :
    Flat (fun t x y => exp (-t*casimir p) * (c * chi hn p (point (X x y))).re * E t x y) := by
  obtain ⟨d,hd⟩ := h.clear
  convert! h.separate.alt (c*d) p using 1
  funext t x y
  rw [← Complex.re_ofReal_mul,← Complex.re_mul_ofReal,hd,mul_add (-t),exp_add,
    Complex.ofReal_mul,← chi_clear hn p (h.zero x y)]
  congr 1
  ring

end
end HeatKernel.FirstFoot.SmallRanks
