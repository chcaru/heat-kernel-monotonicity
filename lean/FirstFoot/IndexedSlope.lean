/-
The tilt correction cancels the dependence on the selected coefficient in the linear time term.
-/
import FirstFoot.IndexedProfile

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t y : ℝ} {L : IntegerLaw}

theorem indexed_profile_deriv (p : ℕ) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    HasDerivAt (fun u => log (indexedProfile m (p+1) t u))
      (2*t*((p+1:ℝ)+y)/(m+1) + score m (y+p) t - m*(cos (π*y)*π / sin (π*y))) y := by
  have hd := ((((hasDerivAt_id' y).const_add (p+1:ℝ)).pow 2).const_mul t).div_const (m+1:ℝ)
  have he := log_index p hm ht hy hu
  have hs := (((hasDerivAt_id' y).const_mul π).sin.log (sine hy hu).ne').const_mul (m:ℝ)
  refine (((hd.fun_add he).fun_sub hs).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with u h0 h1
    have ha := (Edge.coeff_pos hm ht h0 h1 (p+1)).ne'
    rw [indexedProfile]
    push_cast
    rw [Real.log_div (mul_ne_zero (exp_pos _).ne' ha) (pow_ne_zero _ (sine h0 h1).ne'),
      Real.log_mul (exp_pos _).ne' ha,Real.log_exp,Real.log_pow,Pi.pow_apply]
  · norm_num
    ring

theorem indexed_corrected_deriv (p : ℕ) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    HasDerivAt (fun u => log (indexedCorrected m (p+1) t u))
      (2*t*y + score m (y+p) t - m*(cos (π*y)*π / sin (π*y))) y := by
  have hd := (((hasDerivAt_id' y).sub_const ((p+1:ℝ)/m)).pow 2).const_mul (t*m/(m+1))
  refine ((hd.fun_add (indexed_profile_deriv p hm ht hy hu)).congr_of_eventuallyEq
    ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with u h0 h1
    rw [indexedCorrected,Real.log_mul (exp_pos _).ne' (indexed_pos _ hm ht h0 h1).ne',
      Real.log_exp,Nat.cast_succ]
    rfl
  · have hp : 0 < (m:ℝ) := by exact_mod_cast hm
    norm_num
    field_simp
    ring

theorem mixed_from (p : ℕ) (hm : 2 ≤ m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1)
    (hl : LawFrom m p ht y L) :
    HasDerivAt (indexedSlope m (p+1) y) (2*(L.mean-(p+1:ℝ))) t := by
  have hd := ((hasDerivAt_id' t).const_mul 2).mul_const y
  have h := (hd.fun_add (score_from p hm ht hy hu hl)).sub_const (m*(cos (π*y)*π / sin (π*y)))
  rw [show 2*1*y + 2*(L.mean-1-(y+p)) = 2*(L.mean-(p+1:ℝ)) by ring] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  exact (indexed_corrected_deriv p (by omega) hs hy hu).deriv

end Mixed

end
end HeatKernel.FirstFoot
