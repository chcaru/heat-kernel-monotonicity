/-
Extract the coefficient from a single angular first moment and a vanishing time fraction.
-/
import PolarHeat.FlowControl

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section




variable {I J a b H Z W u C L τ ε : ℝ}

def price (C L : ℝ) :=
  6*C*(1+|L|) + C*(1+C) + 2*C*(6*C*(1+|L|)+|L|+C)

lemma first_moment (hi : 0 < I) (hu : 0 ≤ u) (hs : u ≤ 1) (hc : 0 ≤ C)
    (hj : |J-L*I| ≤ 6*C*(1+|L|)*u*I) (hh : |H| ≤ C*I) (hz : Z = 2*u*(J-H)) :
    |Z| ≤ 2*(6*C*(1+|L|)+|L|+C)*u*I := by
  have ha : |J| ≤ (6*C*(1+|L|)+|L|)*I := by
    have h := abs_sub_abs_le_abs_sub J (L*I)
    rw [abs_mul,abs_of_pos hi] at h
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 6*C*(1+|L|) by positivity)) hi.le
    linarith
  rw [hz,abs_mul,abs_of_nonneg (mul_nonneg two_pos.le hu)]
  calc
    _ ≤ 2*u*(|J|+|H|) := mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity)
    _ ≤ 2*u*((6*C*(1+|L|)+|L|)*I+C*I) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hh) (by positivity)
    _ = _ := by ring

lemma extract (hi : 0 < I) (hu : 0 ≤ u) (hs : u ≤ 1) (hc : 0 ≤ C)
    (hτ : 0 < τ) (he : u ≤ ε*τ) (hb : |b| ≤ C)
    (hj : |J-L*I| ≤ 6*C*(1+|L|)*u*I) (hh : |H| ≤ C*I)
    (hz : Z = 2*u*(J-H)) (hw : W ≤ C*u*I)
    (hr : |J-(L+τ*a)*I-b*Z| ≤ C*(ε*τ*I+W)) :
    |a| ≤ price C L * ε := by
  let D := 6*C*(1+|L|)
  have hd : 0 ≤ D := by unfold D;positivity
  have hu' : u*I ≤ ε*τ*I := mul_le_mul_of_nonneg_right he hi.le
  have hz' := first_moment hi hu hs hc hj hh hz
  have hb' : |b*Z| ≤ C * (2*(D+|L|+C)*u*I) := by
    rw [abs_mul]
    exact mul_le_mul hb hz' (abs_nonneg _) hc
  apply le_of_mul_le_mul_right _ (mul_pos hτ hi)
  rw [← abs_of_pos (mul_pos hτ hi),← abs_mul]
  have hv : a*(τ*I) = J-L*I-(J-(L+τ*a)*I-b*Z)-b*Z := by ring
  rw [hv,abs_of_pos (mul_pos hτ hi)]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub ..) hb').trans ?_)
  refine (add_le_add_left (add_le_add hj hr) _).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hu' hd
  have h₂ := mul_le_mul_of_nonneg_left hw hc
  have h₃ := mul_le_mul_of_nonneg_left hu' (mul_nonneg hc hc)
  have h₄ := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 2*C*(D+|L|+C) by positivity)
  unfold price
  unfold D at *
  linarith only [h₁,h₂,h₃,h₄]
end
end PolarHeat.Face
