/-
Logarithmic derivatives of normalized real products are sums of occupation probabilities.
-/
import FirstFoot.SampleEntire
import FirstFoot.TiltLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {X U : ℤ → ℝ} (h : Tails U)

theorem derivative_sum (c x : ℝ) :
    HasSum (fun j : ℤ => term c (D (h.law c).mass) j x)
      ((radial h c x * (h.law x).mean : ℝ) : ℂ) := by
  have he : HasSum (fun j : ℤ => (j:ℝ)*(h.law x).mass j) (h.law x).mean :=
    (h.law x).integrable.hasSum
  refine (Complex.hasSum_ofReal.mpr (he.mul_left (radial h c x))).congr_fun fun j => ?_
  have hm : exp (j*(x-c)) * (h.law c).mass j = radial h c x * (h.law x).mass j :=
    congrFun (law_scale h c x) j
  rw [term,← Complex.ofReal_sub,← Complex.ofReal_intCast,← Complex.ofReal_mul,
    ← Complex.ofReal_exp,← Complex.ofReal_mul,D,mul_left_comm _ (j:ℝ) ((h.law x).mass j),← hm]
  congr 1
  ring

theorem radial_deriv (c x : ℝ) :
    HasDerivAt (radial h c) (radial h c x * (h.law x).mean) x := by
  have hd : HasDerivAt (canon h c) ((radial h c x * (h.law x).mean : ℝ) : ℂ) (x:ℂ) :=
    (differentiated (law_rapid h c) (rapid_D (law_rapid h c)) c x).congr_deriv
      (derivative_sum h c x).tsum_eq
  simpa only [canon_real,Complex.ofReal_re] using hd.real_of_complex

theorem log_deriv (c x : ℝ) :
    HasDerivAt (fun t => log (radial h c t)) (h.law x).mean x := by
  have hp := (radial_pos h c x).ne'
  simpa only [mul_div_cancel_left₀ _ hp] using (radial_deriv h c x).log hp

theorem mean_sum (x : ℝ) : HasSum (tiltTerm U x) (h.law x).mean := by
  have hs : Summable (tiltTerm U x) := by
    refine Summable.of_norm_bounded (h x) fun i => ?_
    rw [Real.norm_eq_abs,odds]
    split
    next hi =>
      rw [tilt_neg hi,abs_neg,abs_of_pos (by positivity)]
      exact div_le_self (exp_pos _).le (le_add_of_nonneg_right (exp_pos _).le)
    next hi =>
      rw [tilt_pos (lt_of_not_ge hi),abs_of_pos (by positivity)]
      exact div_le_self (exp_pos _).le (le_add_of_nonneg_right (exp_pos _).le)
  suffices he : (h.law x).mean = ∑' j, tiltTerm U x j by rw [he]; exact hs.hasSum
  refine tendsto_nhds_unique (h.active x).mean ((paired_series hs.hasSum).tendsto_sum_nat.congr
    fun N => sum_congr rfl fun j _ => ?_)
  rw [tilt_pos (show (0:ℤ) < (j:ℤ)+1 by omega),tilt_neg (show -(j:ℤ) ≤ 0 by omega),
    pair,mean_plus,mean_flip,mean_bern,mean_bern]
  rfl

theorem previous_mean (x : ℝ) :
    HasSum (tiltTerm (previous U) x) ((h.law x).mean+1) := by
  refine (((Equiv.subRight (1:ℤ)).hasSum_iff.mpr (mean_sum h x)).add
    (hasSum_ite_eq (1:ℤ) (1:ℝ))).congr_fun fun i => ?_
  simp only [tiltTerm,previous,Function.comp_apply,Equiv.subRight_apply]
  split_ifs <;> first | omega | linarith

theorem mean_order (hx : Tails X) (hg : Gaps X U) (x : ℝ) :
    (hx.law x).mean ≤ (h.law x).mean ∧ (h.law x).mean ≤ (hx.law x).mean + 1 := by
  have hu {Y Z : ℤ → ℝ} (i : ℤ) (hi : Y i < Z i) : tiltTerm Z x i ≤ tiltTerm Y x i := by
    simp only [tiltTerm,logistic]
    exact sub_le_sub (one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (exp_le_exp.mpr (sub_le_sub_right hi.le _)) _)) le_rfl
  exact ⟨hasSum_le (fun i => hu i (hg i).2) (mean_sum hx x) (mean_sum h x),
    hasSum_le (fun i => hu i (hg i).1) (mean_sum h x) (previous_mean hx x)⟩

end Sampling

end
end HeatKernel.FirstFoot
