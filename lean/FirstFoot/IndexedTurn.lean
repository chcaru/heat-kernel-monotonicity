/-
Keep the normalization at the selected coefficient while differentiating in the turn.
-/
import FirstFoot.SlideSeries
import FirstFoot.GaussDeform

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

variable {t : ℝ} {P : Coeff}

theorem moved_value (U : Series) (p : ℕ) (c y x h : ℝ)
    (hn : (U.move p).f (y+h) 0 ≠ 0) :
    ((U.move p).f (y+h) 0 * exp (-↑p*c)) * exp ((y+p+h+1)*x) *
      value c ((U.move p).normal y h) x = exp ((y+h+1)*x)*value c (U.f (y+h)) x := by
  rw [Series.normal,value_scale,← slide_factor (U.f (y+h)) p (y+h) c x,
    show y+h+p+1 = y+p+h+1 by ring]
  change _ = exp (-↑p*c) * exp ((y+p+h+1)*x) * value c ((U.move p).f (y+h)) x
  field_simp

theorem make_indexed (m σ p : ℕ) (ht : 0 < t) (c y : ℝ)
    (hn : ((coefficients m 1 σ ht c).move p).f y 0 ≠ 0)
    (hp : ((coefficients m 1 σ ht c).move p).normal y 0 = P) :
    ∃ A : Deformation P, Turn (bank m σ y 2) t (y+p) c A ∧
      A.values = ((coefficients m 1 σ ht c).move p).normal y := by
  let U := coefficients m 1 σ ht c
  let V := U.move p
  obtain ⟨A,ha⟩ := V.deformation y hn hp
  have hg : V.f (y+0) 0 ≠ 0 := by simpa only [add_zero] using hn
  have he := V.shifted y 0 0
  refine ⟨A,⟨fun h => V.f (y+h) 0 * exp (-↑p*c),_,mul_ne_zero hg (exp_pos _).ne',
    he.mul_const _,?_,?_⟩,ha⟩
  · intro x
    rw [strip_turn,coefficient_value m 1 σ ht c,Nat.cast_one,one_mul,← hp]
    have hh := moved_value U p c y x 0 hg
    simp only [add_zero] at hh ⊢
    exact hh.symm
  intro x
  apply (tangent m σ y x ht).congr_of_eventuallyEq
  filter_upwards [he.continuousAt.eventually_ne hg] with h hh
  rw [ha,coefficient_value m 1 σ ht c,Nat.cast_one,one_mul]
  exact moved_value U p c y x h hh

end Gaussian

end
end HeatKernel.FirstFoot
