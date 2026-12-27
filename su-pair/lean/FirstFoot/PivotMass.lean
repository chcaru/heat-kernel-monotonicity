/-
Removing the auxiliary tilt gives the exact power and the leading constant of the winding coefficient.
-/
import FirstFoot.PivotFactor

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {m d j a b : ℕ} {t : ℝ}

def scaledCoeff (d j : ℕ) (t y : ℝ) :=
  exp ((j+y^2)*t) * Edge.coeff (d+j) t y j / (2*t)^(d*j)

theorem factor_eq (d j : ℕ) (ht : 0 < t) :
    factor d j t = ((2*t)^(j*j))⁻¹ / (factorials d * factorials j) := by
  rw [factor,common_eq d j ht,constant_eq,div_mul_eq_div_div,div_self (by simp)]
  ring

theorem term_eq (d j : ℕ) (ht : 0 < t) (y : ℝ) :
    scaledCoeff d j t y = factorials d * factorials j * term d j y t j := by
  rw [term,factor_eq d j ht,Sharp.mass,Int.cast_natCast,show
    (y^2+(j:ℝ)*tilt d j 0 t)*t =
    (j+y^2)*t + ((j*j:ℕ):ℝ)*log (2*t) - ((d*j:ℕ):ℝ)*log (2*t) by
      unfold tilt
      push_cast
      field_simp
      ring,exp_sub,exp_add,exp_nat_mul,exp_nat_mul,exp_log (by positivity),scaledCoeff]
  have hf := factorials_pos d
  have hg := factorials_pos j
  field_simp

theorem scaled_limit_exact {y : ℝ} (hm : 0 < d+j) (hy : 0 < y) (hu : y < 1) :
    Tendsto (fun t => scaledCoeff d j t y) atTop (𝓝 (factorials d * factorials j * leading d j y)) := by
  refine ((term_limit hm hy hu).const_mul (factorials d * factorials j)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (term_eq d j ht y).symm

end SliceLimit

end
end HeatKernel.FirstFoot
