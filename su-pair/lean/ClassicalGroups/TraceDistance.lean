/-
Distance to the zero sets of the two trace derivatives.
-/
import ClassicalGroups.WallDerivative

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

theorem near_g (hc : cell true x y) : min x (π-x) ≤ π*g x y := by
  have h := g_lower hc
  have hp := mul_le_mul_of_nonneg_left h pi_pos.le
  have hx := cell_x hc
  rcases le_total x (π/2) with h'|h'
  · have hs := Real.mul_le_sin hx h'
    rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hs
    exact (min_le_left _ _).trans (by linarith)
  · have hy : 0 ≤ π-x := sub_nonneg.mpr hc.2.2.1
    have hs := Real.mul_le_sin hy (show π-x ≤ π/2 by linarith)
    rw [sin_pi_sub,div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hs
    exact (min_le_right _ _).trans (by linarith)

theorem near_k (hc : cell true x y) : min y (π/3-y) ≤ π*k x y := by
  have hy := hc.1
  have h' := cell_y hc
  have hq : 0 ≤ π/3-y := sub_nonneg.mpr h'
  have h1 : 1/2 ≤ sin ((y+π/3)/2) := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [pi_pos]) (by linarith)
  have h2 := Real.mul_le_sin (show 0 ≤ (π/3-y)/2 by linarith)
    (by linarith [pi_pos])
  have h3 : 2/π*(π/3-y) ≤ cos x + 2*cos y := by
    have ht := Real.cos_sub_cos y (π/3)
    rw [cos_pi_div_three,show (y-π/3)/2 = -((π/3-y)/2) by ring,sin_neg] at ht
    have h0 : 0 ≤ 2/π*((π/3-y)/2) := by positivity
    linarith [mul_le_mul h1 h2 h0 (by linarith),neg_one_le_cos x]
  have h4 := Real.mul_le_sin hy (show y ≤ π/2 by linarith [pi_pos])
  have hh : 8*y*(π/3-y) ≤ π^2*k x y := by
    have h0 : 0 ≤ 2/π*(π/3-y) := by positivity
    have h5 := mul_le_mul h4 h3 h0 (by exact (by positivity : 0 ≤ 2/π*y).trans h4)
    field_simp at h5
    unfold k
    linarith
  apply le_of_mul_le_mul_left _ pi_pos
  rcases le_total y (π/3-y) with h|h
  · rw [min_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_left (show π/6 ≤ π/3-y by linarith) hy,pi_pos]
  · rw [min_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_left (show π/6 ≤ y by linarith) hq,pi_pos]
end
end HeatKernel.FirstFoot.Triangle
