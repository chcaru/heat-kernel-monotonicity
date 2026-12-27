/-
Time differentiation of the lower logarithmic product, including both infinite tails.
-/
import FirstFoot.MixedMajorant

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {Y : Jets.Path m} {t : ℝ}

def current (Y : Jets.Path m) (t x : ℝ) :=
  ∑' i, Y.v t i * (-tiltTerm (Y.X t) x i)

theorem odds_bound (X : Coeff) (x : ℝ) (i : ℤ) :
    |tiltTerm X x i| ≤ odds X x i := by
  by_cases hi : i ≤ 0
  · rw [tilt_neg hi,abs_neg,abs_of_pos (by positivity),odds,if_pos hi]
    exact div_le_self (exp_pos _).le (le_add_of_nonneg_right (exp_pos _).le)
  rw [tilt_pos (lt_of_not_ge hi),abs_of_pos (by positivity),odds,if_neg hi]
  exact div_le_self (exp_pos _).le (le_add_of_nonneg_right (exp_pos _).le)

theorem moving_term (Y : Jets.Path m) (ht : 0 < t) (x : ℝ) (i : ℤ) :
    HasDerivAt (fun s => log (1+odds (Y.X s) x i)) (Y.v t i * (-tiltTerm (Y.X t) x i)) t := by
  by_cases hi : i ≤ 0
  · simp only [odds,if_pos hi,tilt_neg hi,neg_neg]
    apply (((((Y.velocity i t ht).sub_const x).exp).const_add 1).log (by positivity)).congr_deriv
    ring
  simp only [odds,if_neg hi,tilt_pos (lt_of_not_ge hi)]
  apply (((((Y.velocity i t ht).const_sub x).exp).const_add 1).log (by positivity)).congr_deriv
  ring

theorem Common.weighted (h : Common Y) (ht : 0 < t) (hm : 0 < m) (x : ℝ) :
    Summable fun i => |Y.v t i| * odds (Y.X t) x i := by
  obtain ⟨_,hs,hb⟩ := h.control ht hm x
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (odds_pos _ _ _).le)
    hb.self_of_nhds hs

theorem Common.energy_time (h : Common Y) (ht : 0 < t) (hm : 0 < m) (x : ℝ) :
    HasDerivAt (fun s => energy (Y.X s) x) (current Y t x) t := by
  obtain ⟨u,hs,hb⟩ := h.control ht hm x
  obtain ⟨l,r,hin,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {s | 0 < s ∧ ∀ i, |Y.v s i| * odds (Y.X s) x i ≤ u i} ∈ 𝓝 t from
      (eventually_gt_nhds ht).and hb)
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun i s => log (1+odds (Y.X s) x i))
    (g' := fun i s => Y.v s i * (-tiltTerm (Y.X s) x i))
    hs isOpen_Ioo isPreconnected_Ioo (fun i s h => moving_term Y (hi h).1 x i)
    ?_ hin (summable_log_one_add_of_summable ((Y.tail ht) x)) hin
  intro i s h
  rw [Real.norm_eq_abs,abs_mul,abs_neg]
  exact (mul_le_mul_of_nonneg_left (odds_bound _ _ _) (abs_nonneg _)).trans ((hi h).2 i)

end Mixed

end
end HeatKernel.FirstFoot
