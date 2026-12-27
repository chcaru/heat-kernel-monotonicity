/-
The centered log product and the occupation mean have the same derivative.
-/
import FirstFoot.ZeroShift

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {X : ℤ → ℝ} {a b x : ℝ}

def energy (X : ℤ → ℝ) (x : ℝ) := ∑' i, log (1+odds X x i)

theorem energy_term (X : ℤ → ℝ) (x : ℝ) (i : ℤ) :
    HasDerivAt (fun z => log (1+odds X z i)) (tiltTerm X x i) x := by
  by_cases h : i ≤ 0
  · simp only [odds,if_pos h,tilt_neg h]
    simpa only [mul_neg,mul_one,neg_div] using
      ((((hasDerivAt_id' x).const_sub (X i)).exp).const_add 1).log (by positivity)
  simp only [odds,if_neg h,tilt_pos (lt_of_not_ge h)]
  simpa only [mul_one] using
    ((((hasDerivAt_id' x).sub_const (X i)).exp).const_add 1).log (by positivity)

theorem energy_bound (X : ℤ → ℝ) (i : ℤ) (ha : a < x) (hb : x < b) :
    ‖tiltTerm X x i‖ ≤ odds X a i + odds X b i := by
  rw [Real.norm_eq_abs]
  by_cases h : i ≤ 0
  · rw [tilt_neg h,abs_neg,abs_of_pos (by positivity)]
    simp only [odds,if_pos h]
    refine le_trans (div_le_self (exp_pos _).le (le_add_of_nonneg_right (exp_pos _).le)) ?_
    exact (exp_le_exp.mpr (sub_le_sub_left ha.le _)).trans (le_add_of_nonneg_right (exp_pos _).le)
  rw [tilt_pos (lt_of_not_ge h),abs_of_pos (by positivity)]
  simp only [odds,if_neg h]
  refine le_trans (div_le_self (exp_pos _).le (le_add_of_nonneg_right (exp_pos _).le)) ?_
  exact (exp_le_exp.mpr (sub_le_sub_right hb.le _)).trans (le_add_of_nonneg_left (exp_pos _).le)

theorem energy_deriv (hx : Tails X) (x : ℝ) :
    HasDerivAt (energy X) (hx.law x).mean x := by
  have hs : x ∈ Set.Ioo (x-1) (x+1) := ⟨by linarith,by linarith⟩
  exact (hasDerivAt_tsum_of_isPreconnected
    (g := fun i z => log (1+odds X z i)) (g' := fun i z => tiltTerm X z i)
    ((hx (x-1)).add (hx (x+1))) isOpen_Ioo isPreconnected_Ioo
    (fun i y _ => energy_term X y i) (fun i _ hy => energy_bound X i hy.1 hy.2) hs
    (summable_log_one_add_of_summable (hx x)) hs).congr_deriv (mean_sum hx x).tsum_eq

theorem difference (hx : Tails X) (x : ℝ) :
    log (radial hx 0 x) = energy X x - energy X 0 := by
  have hd (z : ℝ) : HasDerivAt (fun w => energy X w - log (radial hx 0 w)) 0 z := by
    simpa only [sub_self] using (energy_deriv hx z).fun_sub (log_deriv hx 0 z)
  have he := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) x 0
  simp only [radial_self,log_one,sub_zero] at he
  linarith

end ThetaRows

end
end HeatKernel.FirstFoot
