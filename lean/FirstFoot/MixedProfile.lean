/-
Normalize the first coefficient by the Gaussian and the confluent sine denominator.
-/
import FirstFoot.MixedIdentity

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t y : ℝ} {L : IntegerLaw}

/-- The determinant profile on the edge, up to a scalar independent of the turn. -/
def profile (m : ℕ) (t y : ℝ) :=
  exp (t * (1+y)^2 / (m+1)) * Edge.coeff m t y 1 / sin (π*y)^m

def spatial (m : ℕ) (t : ℝ) := deriv (fun y => log (profile m t y)) (foot (m+1))

theorem sine (hy : 0 < y) (hu : y < 1) : 0 < sin (π*y) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_right pi_pos hu)

theorem positive (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    0 < profile m t y :=
  div_pos (mul_pos (exp_pos _) (Edge.coeff_pos hm ht hy hu _)) (pow_pos (sine hy hu) _)

theorem profile_deriv (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    HasDerivAt (fun u => log (profile m t u))
      (2*t*(1+y)/(m+1) + score m y t - m*(cos (π*y)*π / sin (π*y))) y := by
  have hd := ((((hasDerivAt_id' y).const_add 1).pow 2).const_mul t).div_const (m+1:ℝ)
  have he : HasDerivAt (fun u => log (Edge.coeff m t u 1)) (score m y t) y :=
    (log_coeff_deriv hm ht hy hu 0).differentiableAt.hasDerivAt
  have hs := (((hasDerivAt_id' y).const_mul π).sin.log (sine hy hu).ne').const_mul (m:ℝ)
  refine (((hd.fun_add he).fun_sub hs).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with u h0 h1
    have ha := (Edge.coeff_pos hm ht h0 h1 1).ne'
    rw [profile,Real.log_div (mul_ne_zero (exp_pos _).ne' ha) (pow_ne_zero _ (sine h0 h1).ne'),
      Real.log_mul (exp_pos _).ne' ha,Real.log_exp,Real.log_pow,Pi.pow_apply]
  · norm_num
    ring

theorem foot_eq (m : ℕ) : foot (m+1) = 1/(m:ℝ) := by
  simp [foot]

theorem correction (hm : 0 < m) : (1+foot (m+1))/(m+1) = foot (m+1) := by
  rw [foot_eq]
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  field_simp

theorem mixed (hm : 2 ≤ m) (ht : 0 < t) (hl : FirstLaw m ht L) :
    HasDerivAt (spatial m) (2*(L.mean-1)) t := by
  have hm' : 0 < m := by omega
  let y := foot (m+1)
  obtain ⟨hy,hu⟩ := foot_open hm
  have hd := (((hasDerivAt_id' t).const_mul 2).mul_const ((1+y)/(m+1)))
  have h := (hd.fun_add (at_foot hm ht hl)).sub_const (m*(cos (π*y)*π / sin (π*y)))
  have he : 2*1*((1+y)/(m+1)) + 2*(L.mean-1-foot (m+1)) = 2*(L.mean-1) := by
    rw [show (1+y)/(m+1) = foot (m+1) from correction hm']
    ring
  rw [he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [spatial,(profile_deriv hm' hs hy hu).deriv,mul_div_assoc]

/-- The Euclidean Gaussian correction about the projection D = 1/m.
Its first derivative vanishes at the projection itself. -/
def corrected (m : ℕ) (t y : ℝ) :=
  exp (t*m/(m+1)*(y-1/(m:ℝ))^2) * profile m t y

def slope (m : ℕ) (y t : ℝ) := deriv (fun u => log (corrected m t u)) y

theorem corrected_pos (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    0 < corrected m t y :=
  mul_pos (exp_pos _) (positive hm ht hy hu)

theorem corrected_deriv (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    HasDerivAt (fun u => log (corrected m t u))
      (2*t*y + score m y t - m*(cos (π*y)*π / sin (π*y))) y := by
  have hd := (((hasDerivAt_id' y).sub_const (1/(m:ℝ))).pow 2).const_mul (t*m/(m+1))
  refine ((hd.fun_add (profile_deriv hm ht hy hu)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with u h0 h1
    rw [corrected,Real.log_mul (exp_pos _).ne' (positive hm ht h0 h1).ne',Real.log_exp]
    rfl
  · have hp : 0 < (m:ℝ) := by exact_mod_cast hm
    norm_num
    field_simp
    ring

theorem log_slope (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    HasDerivAt (fun u => log (corrected m t u)) (slope m y t) y :=
  (corrected_deriv hm ht hy hu).differentiableAt.hasDerivAt

theorem mixed_at (hm : 2 ≤ m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1)
    (hl : LawAt m ht y L) :
    HasDerivAt (slope m y) (2*(L.mean-1)) t := by
  have hd := ((hasDerivAt_id' t).const_mul 2).mul_const y
  have h := (hd.fun_add (at_turn hm ht hy hu hl)).sub_const (m*(cos (π*y)*π / sin (π*y)))
  rw [show 2*1*y + 2*(L.mean-1-y) = 2*(L.mean-1) by ring] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  exact (corrected_deriv (by omega) hs hy hu).deriv

theorem slope_projection (hm : 2 ≤ m) (ht : 0 < t) :
    slope m (foot (m+1)) t = spatial m t := by
  have hm' : 0 < m := by omega
  obtain ⟨hy,hu⟩ := foot_open hm
  rw [slope,spatial,(corrected_deriv hm' ht hy hu).deriv,
    (profile_deriv hm' ht hy hu).deriv,mul_div_assoc (2*t),correction hm']

end Mixed

end
end HeatKernel.FirstFoot
