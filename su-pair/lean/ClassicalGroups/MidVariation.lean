/-
Derivative estimates at the midpoint, to first and to second order.
-/
import ClassicalGroups.EdgeMaximum

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}

theorem half_in : (1:ℝ)/2 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num

namespace Fine
variable (W : Fine m T z C)
include W
theorem half_remainder :
    |variation m T (1/2) + unit m*gradient m T (1/2)^2/2| ≤ C*delta m z*unit m := by
  have he := W.Q half_in
  have hv := W.V half_in
  rw [scale,abs_le] at he hv
  rw [variation,abs_le]
  constructor <;> linarith only [he.1,he.2,hv.1,hv.2]

theorem half_variation : |variation m T (1/2)| ≤ (C+10000)*unit m := by
  have hv := W.bound_v half_in
  have hb : gradient m T (1/2)^2 ≤ 169 := by nlinarith [abs_le.mp hv]
  have hr := abs_le.mp W.half_remainder
  rw [abs_le]
  constructor <;> linarith only [W.Cdt,hr.1,hr.2,W.u_pos,
    mul_le_mul_of_nonneg_left hb W.u_pos.le,
    mul_nonneg W.u_pos.le (sq_nonneg (gradient m T (1/2)))]

theorem half_square :
    |gradient m T (1/2)^2 - curvature z^2/4| ≤ 10*(C+156)*unit m := by
  have ha : |gradient m T (1/2)-curvature z*(1/2)| ≤ 20 := by
    have hg := abs_le.mp (W.bound_v half_in)
    have hc := curv_bounds W.toScale
    rw [abs_le]
    constructor <;> linarith [hg.1,hg.2,hc.1,hc.2]
  have hp := mul_le_mul (W.vv half_in) ha (abs_nonneg _) (by
    have := W.cost
    have := W.u_pos
    positivity)
  rw [← abs_mul,show (gradient m T (1/2)+curvature z*(1/2))*
    (gradient m T (1/2)-curvature z*(1/2)) =
      gradient m T (1/2)^2-curvature z^2/4 by ring] at hp
  linarith only [hp]

theorem corrected_variation :
    |variation m T (1/2)+curvature z^2*unit m/8| ≤
      121*(C+10000)*delta m z*unit m := by
  have hs := abs_le.mp W.half_square
  have ht := (mul_le_mul_of_nonneg_left W.u_delta
    (show 0 ≤ 10*(C+156) by linarith [W.cost]))
  have hr := abs_le.mp W.half_remainder
  rw [abs_le]
  constructor <;> linarith only [hr.1,hr.2,
    mul_le_mul_of_nonneg_right (hs.2.trans ht) W.u_pos.le,
    mul_le_mul_of_nonneg_right (neg_le.mp (hs.1.trans' (neg_le_neg ht))) W.u_pos.le,
    mul_nonneg (delta_positive W.toScale).le W.u_pos.le]

end Fine
end
end HeatKernel.FirstFoot.Layer
