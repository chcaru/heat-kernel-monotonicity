/-
The quantitative gap estimates in Section 8. The bound for the quotient of
hyperbolic sines follows by a polynomial comparison after exponentiation.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
open Real

namespace HeatKernel.FirstFoot
noncomputable section

/-- The two bounds for the longer gap when no site intervenes. -/
structure GapBounds (S L : ℝ) : Prop where
  pos : 0 < S
  le : S ≤ L
  relative : L ≤ 9*S/8
  additive : L ≤ S + log (13/9)

/-- The negative derivative of the pair force. -/
def stiffness (y : ℝ) : ℝ :=
  (3 + 2*sinh (y/2)^2) / (2*sinh (y/2)^4)

/-- A truncated binomial sum for the exponential of the smaller gap. -/
private theorem pow_eight_bound {u : ℝ} (h : 0 ≤ u) :
    1 + 8*u + 28*u^2 ≤ (1+u)^8 := by
  have he : (1+u)^8 = 1 + 8*u + 28*u^2 +
      u^3*(56 + 70*u + 56*u^2 + 28*u^3 + 8*u^4 + u^5) := by ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

private theorem small_poly {a : ℝ} (ha : 1 ≤ a) (hu : a ≤ 121/100) :
    4 ≤ (5-4*a)*a*(8+28*(a^2-1)) := by
  let d := a-1
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have h : d ≤ 21/100 := by dsimp [d]; linarith
  have h2 := mul_le_mul_of_nonneg_left h hd
  have h3 := mul_le_mul_of_nonneg_left h (sq_nonneg d)
  have h4 := mul_le_mul_of_nonneg_left h (pow_nonneg hd 3)
  have he : (5-4*a)*a*(8+28*(a^2-1)) = 8+32*d-172*d^2-308*d^3-112*d^4 := by
    dsimp [d]; ring
  rw [he]
  linarith only [h,h2,h3,h4]

private theorem exp_compare {a v : ℝ} (ha : 1 ≤ a) (hu : a ≤ 121/100)
    (hv : (a^2)^8 ≤ v) : 4*(a^2*v-1) ≤ 5*a*(v-1) := by
  have ht : 0 ≤ a^2-1 := by nlinarith
  have h := pow_eight_bound ht
  rw [show 1 + (a^2 - 1) = a^2 by ring] at h
  have hp : 0 ≤ (5-4*a)*a := mul_nonneg (by linarith) (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left (h.trans hv) hp
  have h₂ := mul_le_mul_of_nonneg_right (small_poly ha hu) ht
  linarith only [h₁,h₂]

private theorem sinh_exp_form (s : ℝ) :
    sinh (s/2) = (exp s-1)/(2*exp (s/2)) := by
  have hr : exp s = exp (s/2)*exp (s/2) := by rw [← exp_add, add_halves]
  rw [sinh_eq, exp_neg, hr]
  field_simp

/-- The 5/4 bound holds also for a vanishing difference of gaps. -/
theorem GapBounds.hyp {S L : ℝ} (h : GapBounds S L) :
    sinh (L/2) ≤ (5/4) * sinh (S/2) := by
  let a := exp ((L-S)/2)
  have ha : 1 ≤ a := Real.one_le_exp_iff.mpr (by linarith [h.le])
  have h2 : a^2 = exp (L-S) := by
    dsimp [a]; rw [sq, ← exp_add, add_halves]
  have hu : a ≤ 121/100 := by
    have hh : a^2 ≤ 13/9 := by
      rw [h2, ← le_log_iff_exp_le (by norm_num : (0:ℝ) < 13/9)]
      linarith [h.additive]
    nlinarith
  have hv : (a^2)^8 ≤ exp S := by
    rw [h2, ← exp_nat_mul, exp_le_exp]
    norm_num
    linarith [h.relative]
  have he : exp (L/2) = a * exp (S/2) := by
    dsimp [a]; rw [← exp_add]; congr 1; ring
  have he' : exp L = a^2 * exp S := by rw [h2, ← exp_add, sub_add_cancel]
  rw [sinh_exp_form, sinh_exp_form, he, he']
  have ha0 : 0 < a := by linarith
  field_simp
  linarith only [exp_compare ha hu hv]

theorem sinh_double (y : ℝ) : sinh y = 2*sinh (y/2)*cosh (y/2) := by
  rw [← sinh_two_mul, mul_div_cancel₀ y (by norm_num : (2:ℝ) ≠ 0)]

theorem stiffness_pos {L : ℝ} (hL : 0 < L) : 0 < stiffness L := by
  unfold stiffness
  positivity

/-- The comparison between the force derivative and the bound on the pair sum. -/
theorem GapBounds.margin {S L B : ℝ} (h : GapBounds S L)
    (hB : B ≤ 3/16 * (cosh (S/2) / sinh (S/2))) :
    17/8 * B < √(stiffness L / 12) * sinh S := by
  have hS := h.pos
  have hL := hS.trans_le h.le
  have hs : 0 < sinh (S/2) := by positivity
  have hl : 0 < sinh (L/2) := by positivity
  have hc := cosh_pos (S/2)
  have hK := stiffness_pos hL
  have hr : 0 < √(stiffness L / 12) := by positivity
  have ht : 51/256 < √(stiffness L / 12) * sinh (S/2)^2 := by
    apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hp := pow_le_pow_left₀ hl.le h.hyp 4
    unfold stiffness
    field_simp
    nlinarith only [hp, pow_pos hs 4, mul_nonneg (sq_nonneg (sinh (L/2))) (pow_nonneg hs.le 4)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 17/8)) ?_
  rw [sinh_double S]
  field_simp
  linarith only [ht]

end
end HeatKernel.FirstFoot
