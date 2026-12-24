/-
From bounded one-step changes to subcritical growth on the two testing families.
-/
import FirstFoot.SampleSize

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

theorem iterate_size {f : ℝ → ℝ} {D p : ℝ} (h : ∀ x, |f (x+p)-f x| ≤ D)
    (y : ℝ) (j : ℤ) : f (y+j*p) ≤ f y + |(j:ℝ)| * D := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have he := (abs_le.mp (h (y+i*p))).2
    rw [Int.cast_add,Int.cast_one,Int.cast_natCast,abs_of_nonneg (by positivity),
      add_mul,one_mul,← add_assoc]
    rw [Int.cast_natCast,abs_of_nonneg (by positivity)] at ih
    linarith only [ih,he]
  | pred i ih =>
    have he := (abs_le.mp (h (y+(-(i:ℝ)-1)*p))).1
    rw [show y+(-(i:ℝ)-1)*p+p = y+(-(i:ℝ))*p by ring] at he
    rw [Int.cast_sub,Int.cast_one,Int.cast_neg,Int.cast_natCast,
      abs_of_nonpos (by have := Nat.cast_nonneg (α := ℝ) i; linarith)]
    rw [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (by positivity)] at ih
    linarith only [ih,he]

theorem linear_bound (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, ∀ x : ℝ, L ≤ x → A+B*x ≤ ε * exp x := by
  have h := (((isLittleO_pow_exp_atTop (n := 0)).const_mul_left A).add
    ((isLittleO_pow_exp_atTop (n := 1)).const_mul_left B)).def hε
  obtain ⟨L,hL⟩ := eventually_atTop.mp h
  refine ⟨L,fun x hx => (le_abs_self _).trans ?_⟩
  simpa only [Real.norm_eq_abs,pow_zero,pow_one,mul_one,abs_of_pos (exp_pos _)] using hL x hx

variable {X : ℤ → ℝ} {n : ℕ} {T c : ℝ} {F : ℂ → ℂ} {a d : ℂ}

theorem drift_growth (h : Tails X) (ht : 0 < T)
    (hd : Differentiable ℂ F) (hr : Rolls F) (hp : Multiplier (canon h c) n T a)
    (hf : ∀ z : ℂ, F (z+((2*T:ℝ):ℂ)) = a * Complex.exp (n*z) * (F z + d*canon h c z))
    (ha : a ≠ 0) : Growth h T c F := by
  intro ε hε
  obtain ⟨A,hA⟩ := size_bdd h hd hr c (firstLine X)
  obtain ⟨B,hB⟩ := size_bdd h hd hr c (lastLine X)
  let D := ‖d‖/(2*T)
  let Y := max |firstLine X| |lastLine X|
  obtain ⟨L,hL⟩ := linear_bound (max A B+D*Y) D hε
  refine ⟨L,fun j y hy x he hl t => ?_⟩
  apply (div_le_iff₀ (radial_pos h c x)).mp
  have hy' : sizeAt h c F y t ≤ max A B ∧ |y| ≤ Y := by
    rcases hy with rfl|rfl
    · exact ⟨(hA t).trans (le_max_left _ _),le_max_left _ _⟩
    exact ⟨(hB t).trans (le_max_right _ _),le_max_right _ _⟩
  have hj : |(j:ℝ)| * ‖d‖ ≤ D*(|x|+Y) := by
    have h1 : |(j:ℝ)| * (2*T) ≤ |x|+Y := by
      rw [← abs_of_pos (by positivity : 0 < 2*T),← abs_mul,
        show (j:ℝ)*(2*T) = x-y by rw [he]; ring]
      exact (abs_sub _ _).trans (add_le_add le_rfl hy'.2)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D by unfold D; positivity)
    refine le_trans (le_of_eq ?_) h2
    unfold D
    field_simp
  refine le_trans ?_ (hL _ hl)
  have hi := iterate_size (f := fun u => sizeAt h c F u t) (fun u => size_one h hp hf ha u t) y j
  change sizeAt h c F x t ≤ _
  rw [← he] at hi
  linarith only [hi,hy'.1,hj]

end Sampling

end
end HeatKernel.FirstFoot
