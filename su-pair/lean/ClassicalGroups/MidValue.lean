/-
The normalized radial value at the midpoint up to O(delta/m²).
-/
import ClassicalGroups.MidExp

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}
def expected (m : ℕ) (z : ℝ) :=
  curvature z*unit m/4 - (amplitude z/4+curvature z^2/32)*unit m^2

namespace Fine
variable (W : Fine m T z C)
include W

theorem factor_error :
    |-(gradient m T (1/2)+curvature z/2-amplitude z*unit m/2)
      -(gradient m T (1/2)+curvature z/2)*(exp (height m T (1/2))-1)
      +curvature z/2*(exp (height m T (1/2))-1+curvature z*unit m/8)| ≤
        500*(C+10000)*delta m z*unit m := by
  have hp := W.u_pos
  have hc := W.cost
  have ha := W.V half_in
  rw [approx,scale,scale,abs_le] at ha
  have hb := mul_le_mul (W.vv half_in) W.exp_offset (abs_nonneg _) (by positivity)
  rw [← abs_mul,abs_le] at hb
  have hg : |curvature z/2| ≤ 6 := by
    have H := curv_bounds W.toScale
    rw [abs_le]
    constructor <;> linarith [H.1,H.2]
  have hd := mul_le_mul hg W.half_exp (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at hd
  have ht := mul_le_mul_of_nonneg_right W.u_delta hp.le
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ C by linarith)
  have hi := mul_nonneg (delta_positive W.toScale).le hp.le
  have hj := mul_le_mul_of_nonneg_right hc hi
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hd.1,hd.2,ht,hm,hi,hj]

theorem midpoint :
    |objective m T (1/2)-expected m z| ≤ 250*(C+10000)*delta m z*unit m^2 := by
  have he : objective m T (1/2)-expected m z =
      (-(gradient m T (1/2)+curvature z/2-amplitude z*unit m/2)
      -(gradient m T (1/2)+curvature z/2)*(exp (height m T (1/2))-1)
      +curvature z/2*(exp (height m T (1/2))-1+curvature z*unit m/8))*(unit m/2) := by
    rw [objective,W.ordinate half_in,expected,scale]
    ring
  have hp := W.u_pos
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < unit m/2)]
  refine (mul_le_mul_of_nonneg_right W.factor_error (by positivity : 0 ≤ unit m/2)).trans_eq ?_
  ring

end Fine
end
end HeatKernel.FirstFoot.Layer
