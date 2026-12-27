/-
Consequences for the Haar-normalized heat profile, with a uniform
quantitative lower bound on every final subinterval.
-/
import SU4.Motion

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


variable {t s : ℝ}

lemma profile_cont (ht : 3/2 ≤ t) : Continuous (profile t) :=
  continuous_iff_continuousAt.mpr fun _ => (diff ht _).continuousAt

lemma profile_curvature (ht : 3/2 ≤ t) (hs : s ∈ rayEnd) :
    Real.exp (-15*(t-3/2)/4) / 6 < _root_.deriv (_root_.deriv (profile t)) s := by
  have h : _root_.deriv (profile t) = fun x => Z (amp t) x * amp t^15 := funext (physical ht)
  have hd := (Z_space (strip_mem (amp_unit ht)) s).mul_const (amp t^15)
  rw [h,hd.deriv,← amp_15]
  have := amp_pos t
  linarith only [mul_lt_mul_of_pos_right (curvature (amp_unit ht) hs)
    (show 0 < amp t^15 by positivity)]

theorem convexity (ht : 3/2 ≤ t) : StrictConvexOn ℝ rayEnd (profile t) := by
  apply strictConvexOn_of_deriv2_pos (convex_Icc _ _) (profile_cont ht).continuousOn
  intro s hs
  exact lt_trans (by positivity) (profile_curvature ht (interior_subset hs))

theorem only_critical (ht : 3/2 ≤ t) (hs : s ∈ rayEnd) :
    _root_.deriv (profile t) s = 0 ↔ s = critical t := by
  have h := good (amp_unit ht)
  have hp := amp_pos t
  rw [physical ht s,critical,← (space_mono h).injOn.eq_iff hs (on_ray h),(location h).2]
  simp [hp.ne']

theorem minimum (ht : 3/2 ≤ t) (hs : s ∈ rayEnd) (hne : s ≠ critical t) :
    profile t (critical t) < profile t s := by
  have h := good (amp_unit ht)
  have hh : Z (amp t) (critical t) = 0 := (location h).2
  have hc : critical t ∈ rayEnd := on_ray h
  have hp := amp_pos t
  have hd (s : ℝ) : HasDerivAt (profile t) (_root_.deriv (profile t) s) s :=
    (diff ht s).differentiableAt.hasDerivAt
  rcases lt_or_gt_of_ne hne with he|he
  · obtain ⟨x,hx,hm⟩ := exists_hasDerivAt_eq_slope (profile t) (_root_.deriv (profile t))
      he (profile_cont ht).continuousOn (fun x _ => hd x)
    have hy : x ∈ rayEnd := ⟨hs.1.trans hx.1.le,hx.2.le.trans hc.2⟩
    have hn := (space_mono h hy hc hx.2).trans_eq hh
    rw [physical ht x,eq_div_iff (sub_ne_zero.mpr he.ne')] at hm
    have hn' := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (pow_pos hp 15))
      (sub_pos.mpr he)
    exact sub_neg.mp (hm ▸ hn' : profile t (critical t) - profile t s < 0)
  obtain ⟨x,hx,hm⟩ := exists_hasDerivAt_eq_slope (profile t) (_root_.deriv (profile t))
    he (profile_cont ht).continuousOn (fun x _ => hd x)
  have hy : x ∈ rayEnd := ⟨hc.1.trans hx.1.le,hx.2.le.trans hs.2⟩
  have hn := hh.symm.trans_lt (space_mono h hc hy hx.1)
  rw [physical ht x,eq_div_iff (sub_ne_zero.mpr he.ne')] at hm
  exact sub_pos.mp (hm ▸ mul_pos (mul_pos hn (pow_pos hp 15)) (sub_pos.mpr he) :
    0 < profile t s - profile t (critical t))

theorem positive (ht : 3/2 ≤ t) (hs : s ∈ Set.Icc (199/200) 1) :
    Real.exp (-15*(t-3/2)/4) / 2000 < _root_.deriv (profile t) s := by
  have hc : (199/200:ℝ) ∈ rayEnd := by norm_num [rayEnd]
  have hy : s ∈ rayEnd := ⟨hc.1.trans hs.1,hs.2⟩
  have h := amp_unit ht
  have hz := (param_anti hc).antitoneOn h (by norm_num [unit]) h.2
  have hh := (space_mono (good h)).monotoneOn hc hy hs.1
  have a := right_at_one.trans_le (hz.trans hh)
  rw [physical ht s,← amp_15]
  linarith only [mul_lt_mul_of_pos_right a (pow_pos (amp_pos t) 15)]

theorem increment (ht : 3/2 ≤ t) {x y : ℝ} (hx : 199/200 ≤ x)
    (hxy : x < y) (hy : y ≤ 1) :
    Real.exp (-15*(t-3/2)/4) / 2000 * (y-x) < profile t y - profile t x := by
  obtain ⟨s,hs,hm⟩ := exists_deriv_eq_slope (profile t) hxy (profile_cont ht).continuousOn
    (fun z _ => (diff ht z).differentiableAt.differentiableWithinAt)
  have hh : s ∈ Set.Icc (199/200) 1 := ⟨hx.trans hs.1.le,hs.2.le.trans hy⟩
  exact (lt_div_iff₀ (sub_pos.mpr hxy)).mp ((positive ht hh).trans_eq hm)

theorem gap_bound (ht : 3/2 ≤ t) :
    Real.exp (-15*(t-3/2)/4) / 500000 < profile t (999/1000) - profile t (199/200) := by
  linarith only [increment ht le_rfl (by norm_num : (199/200:ℝ) < 999/1000) (by norm_num)]

end
end HeatKernel.FirstFoot.Witness
