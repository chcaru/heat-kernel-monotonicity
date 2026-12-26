/-
Endpoint formulas in the exact Gaussian normalization, including both outer coefficients.
-/
import FirstFoot.SliceIsolate
import FirstFoot.IndexedMonotone

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {m d j : ℕ} {y t : ℝ}

def deficit (m j : ℕ) (y : ℝ) :=
  m*(cos (π*y)*π / sin (π*y)) - ((m:ℝ)-j)/y + j/(1-y)

def model (m j : ℕ) (y : ℝ) :=
  y^(m-j)*(1-y)^j / sin (π*y)^m

theorem model_pos (m j : ℕ) (hy : 0 < y) (hu : y < 1) :
    0 < model m j y :=
  div_pos (leading_pos (m-j) j hy hu) (pow_pos (Mixed.sine hy hu) _)

theorem exponent (j : ℕ) (hm : 0 < m) (t y : ℝ) :
    t*m/(m+1)*(y-j/(m:ℝ))^2 + t*(j+y:ℝ)^2/(m+1) = t*y^2 + t*j^2/(m:ℝ) := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast hm
  field_simp
  ring

theorem condensed (j : ℕ) (hm : 0 < m) (t y : ℝ) :
    Mixed.indexedCorrected m j t y =
      exp (t*y^2+t*j^2/(m:ℝ))*Edge.coeff m t y j / sin (π*y)^m := by
  rw [Mixed.indexedCorrected,Mixed.indexedProfile,← mul_div_assoc,← mul_assoc,← exp_add,exponent j hm]

theorem slope_formula (j : ℕ) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    Mixed.indexedSlope m j y t = score m y t j - m*(cos (π*y)*π / sin (π*y)) := by
  have hd := (((hasDerivAt_id' y).pow 2).const_mul t).add_const (t*j^2/(m:ℝ))
  have he := SlopeLimit.level_deriv hm ht hy hu j
  have hs := (((hasDerivAt_id' y).const_mul π).sin.log (Mixed.sine hy hu).ne').const_mul (m:ℝ)
  apply HasDerivAt.deriv
  refine (((hd.fun_add he).fun_sub hs).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with u h0 h1
    have ha := (Edge.coeff_pos hm ht h0 h1 j).ne'
    rw [condensed j hm,log_div (mul_ne_zero (exp_pos _).ne' ha) (pow_ne_zero _ (Mixed.sine h0 h1).ne'),
      log_mul (exp_pos _).ne' ha,log_exp,log_pow,Pi.pow_apply]
  · unfold score
    norm_num
    ring

theorem end_slope (hm : 0 < m) (hj : j ≤ m) (hy : 0 < y) (hu : y < 1) :
    Tendsto (Mixed.indexedSlope m j y) atTop (𝓝 (-deficit m j y)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hh := (score_limit hm hy hu).sub_const (↑(d+j:ℕ)*(cos (π*y)*π / sin (π*y)))
  rw [show rate d j y - ↑(d+j:ℕ)*(cos (π*y)*π / sin (π*y)) = -deficit (d+j) j y by
    rw [rate,deficit,Nat.cast_add]; ring] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (slope_formula j hm ht hy hu).symm

end SliceLimit

end
end HeatKernel.FirstFoot
