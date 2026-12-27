/-
Geometric allocation for the part of the cost common to all pairs.
-/
import FirstFoot.BlockPrices

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace BlockCost

variable {z A B : ℝ}

theorem weight_sum (hz : 0 < z) (N : ℕ) :
    (∑ i ∈ range (N+1), weight z i) * (1-z) ≤ 1+2*z^2+z^3 := by
  have e : (∑ i ∈ range (N+1), weight z i) =
      (1+z)^2 * z * (∑ i ∈ range N, z^i) + 1 := by
    rw [sum_range_succ',Finset.mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i _
      simp only [weight, Nat.succ_ne_zero, if_false, pow_succ]
      ring
  rw [e]
  have h : 0 ≤ (1+z)^2*z*z^N := by positivity
  linarith only [h,congrArg (fun v : ℝ => (1+z)^2*z*v) (geom_sum_mul z N)]

theorem price_two_small (hz : 0 < z) (h : z ≤ 1/9)
    (hp : B^2*(1+2*z) ≤ 32*z) :
    B ≤ 171/100 := by
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_of_mul_le_mul_right _ (show 0 < 1+2*z by positivity)
  linarith

theorem common (hz : 0 < z) (hu : z < 1) (hb : 0 ≤ B)
    (hp : B^2*(1+2*z) ≤ 32*z) (hc : A ≤ 1)
    (ha : 8*z*A ≤ (1-z)^2) (N : ℕ) :
    B*A*(∑ i ∈ range (N+1), weight z i) ≤ 2 := by
  let W := ∑ i ∈ range (N+1), weight z i
  have hw : 0 ≤ W := sum_nonneg fun i _ => weight_nonneg hz.le i
  have hw' : W*(1-z) ≤ 1+2*z^2+z^3 := weight_sum hz N
  rcases le_total z (1/9) with h|h
  · have h' : W ≤ 29/25 := by
      apply le_of_mul_le_mul_right _ (sub_pos.mpr hu)
      linarith only [h,hw',pow_le_pow_left₀ hz.le h 2,pow_le_pow_left₀ hz.le h 3]
    have hr := mul_le_mul_of_nonneg_left hc hb
    have hi : B*A ≤ 171/100 := by linarith [price_two_small hz h hp]
    exact (mul_le_mul hi h' hw (by norm_num)).trans (by norm_num)
  · have hv : B*A ≤ 2*(1-z)^2 := by
      by_cases hA : 0 ≤ A
      · nlinarith only [ha,mul_le_mul_of_nonneg_right (price_two_linear h hp) hA]
      · nlinarith only [mul_nonpos_of_nonneg_of_nonpos hb (le_of_not_ge hA),sq_nonneg (1-z)]
    have hs : (1-z)*(1+2*z^2+z^3) ≤ 1 := by
      linarith only [mul_nonneg hz.le (sq_nonneg (1-z)), show 0 ≤ z^4 by positivity]
    linarith only [hs, mul_le_mul_of_nonneg_left hw' (sub_pos.mpr hu).le,
      mul_le_mul_of_nonneg_right hv hw]

end BlockCost

end
end HeatKernel.FirstFoot
