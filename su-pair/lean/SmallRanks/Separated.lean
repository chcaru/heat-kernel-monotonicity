/-
The plane-wave energy is the squared norm of the centered frequency.
The Weyl alternants are therefore sums of separated solutions.
-/
import SmallRanks.Slices

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians
open Complex (I)

variable {n : ℕ} {X : Slice n}

def Separated (X : Slice n) : Prop :=
  ∀ p : Fin n → ℤ, ∃ u v, casimir p + rhoSq n = freq u v ∧
    ∀ x y : ℝ, wave p (X x y) = Complex.exp (I * ((u:ℂ) * x + (v:ℂ) * y))

theorem oscillation_angle (k : ℤ) (x : ℝ) :
    Weyl.oscillation k (x/(2*π)) = Complex.exp (I*k*(x:ℂ)) := by
  have hp := Complex.ofReal_ne_zero.mpr pi_ne_zero
  unfold Weyl.oscillation Weyl.freq
  congr 1
  push_cast
  field_simp

theorem pair_separated : Separated pair := by
  intro p
  refine ⟨(p 0:ℝ)-p 1,0,?_,?_⟩
  · simp only [casimir,squares,Fin.sum_univ_two,freq]
    push_cast
    ring
  intro x y
  simp only [wave,Fin.prod_univ_two,pair0,pair1,
    oscillation_angle,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem triple_separated : Separated triple := by
  intro p
  refine ⟨(p 0:ℝ)-p 2,(p 0:ℝ)-2*p 1+p 2,?_,?_⟩
  · simp only [casimir,squares,Fin.sum_univ_three,freq]
    push_cast
    ring
  intro x y
  simp only [wave,Fin.prod_univ_three,triple0,triple1,triple2,oscillation_angle,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem Separated.mode (h : Separated X) (c : ℂ) (p : Fin n → ℤ) :
    Flat (fun t x y => (c * (exp (-t*(casimir p + rhoSq n)):ℂ) * wave p (X x y)).re) := by
  obtain ⟨u,v,hu,hv⟩ := h p
  simpa only [tone,hu,hv,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.exp_add,mul_assoc] using Flat.tone c u v

theorem Separated.alt (h : Separated X) (c : ℂ) (p : Fin n → ℤ) :
    Flat (fun t x y => (c * (exp (-t*(casimir p + rhoSq n)):ℂ) * alternant p (X x y)).re) := by
  simp only [alternant_sum,mul_sum,Complex.re_sum]
  apply Flat.sum
  intro σ
  simpa only [Torus.casimir_permute,mul_assoc,mul_left_comm _ ((Equiv.Perm.sign σ:ℤ):ℂ)] using
    h.mode (c*((Equiv.Perm.sign σ:ℤ):ℂ)) (p ∘ σ)

end
end HeatKernel.FirstFoot.SmallRanks
