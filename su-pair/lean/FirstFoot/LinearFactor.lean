/-
The angle and symmetric symbol of one linear factor.
-/
import FirstFoot.Bernoulli
import FirstFoot.DecreasingSymbol
import FirstFoot.PhaseAtom

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

variable {a b x θ φ : ℝ}

theorem faces_linear {p : IntegerLaw} (hφ : φ ∈ Set.Ioo 0 π) (hb : 0 < b)
    (he : p.evenPart θ = b*(1+exp x*cos φ)) (ho : p.oddPart θ = b*(exp x*sin φ)) :
    p.Faces θ (atom φ x) := by
  let u := (exp (-x)+cos φ)/sin φ
  have hs := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hp : 0 < √(1+u^2) := by positivity
  refine ⟨b*(exp x*sin φ)*√(1+u^2),by positivity,?_,?_⟩
  · rw [he,atom,cos_pi_div_two_sub,sin_arctan]
    change _ = _ * (u / √(1+u^2))
    field_simp
    unfold u
    rw [exp_neg]
    field_simp
  rw [ho,atom,sin_pi_div_two_sub,cos_arctan]
  change _ = _ * (1 / √(1+u^2))
  field_simp

theorem bern_cos (ha : 0 < a) (θ : ℝ) :
    (bern ha).evenPart θ = (1+a*cos θ)/(1+a) := by
  rw [((bern ha).cosine θ).unique (bit_eval a (fun j : ℤ => cos (j*θ)))]
  simp only [Int.cast_zero,Int.cast_one,zero_mul,one_mul,cos_zero,mul_one]
  ring

theorem bern_sin (ha : 0 < a) (θ : ℝ) : (bern ha).oddPart θ = a*sin θ/(1+a) := by
  rw [((bern ha).sine θ).unique (bit_eval a (fun j : ℤ => sin (j*θ)))]
  simp only [Int.cast_zero,Int.cast_one,zero_mul,one_mul,sin_zero,mul_zero,zero_add]
  ring

theorem bern_face (hθ : θ ∈ Set.Ioo 0 π) (x : ℝ) :
    (bern (exp_pos x)).Faces θ (atom θ x) := by
  apply faces_linear hθ (show 0 < 1/(1+exp x) by positivity)
  · rw [bern_cos]
    ring
  rw [bern_sin]
  ring

theorem sym_even (p : IntegerLaw) (θ : ℝ) :
    (p.plus p.flip).evenPart θ = (p.evenPart θ)^2+(p.oddPart θ)^2 := by
  rw [even_plus,even_flip,odd_flip]
  ring

theorem bern_pair (ha : 0 < a) :
    ((bern ha).plus (bern ha).flip).evenPart =
      fun θ => (1+2*a*cos θ+a^2)/(1+a)^2 := by
  funext θ
  rw [sym_even,bern_cos,bern_sin]
  field_simp
  linear_combination a^2 * (sin_sq_add_cos_sq θ)

theorem bern_sym (ha : 0 < a) : ((bern ha).plus (bern ha).flip).DecreasingSymbol := by
  refine ⟨Symmetric.reflect _,?_,?_⟩
  · intro θ hθ
    rw [sym_even,bern_sin]
    have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  intro θ hθ
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hd := ((bern ha).plus (bern ha).flip).even_deriv θ
  rw [bern_pair] at hd
  have he := hd.unique (((((hasDerivAt_cos θ).const_mul (2*a)).const_add 1).add_const
      (a^2)).div_const ((1+a)^2))
  have h : 2*a*sin θ/(1+a)^2 > 0 := by positivity
  rw [mul_neg,neg_div,neg_inj] at he
  exact he.symm ▸ h

end IntegerLaw

end
end HeatKernel.FirstFoot
