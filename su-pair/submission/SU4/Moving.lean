/-
Implicit differentiation using just the spatial mean-value theorem.
The curvature bound forces its intermediate point to tend to the
stationary point, where the denominator is strictly positive.
-/
import SU4.Zero

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


variable {v : ℝ}

lemma intermediate {w : ℝ} (hw : Good w) {x y : ℝ} (hx : x ∈ rayEnd) (hy : y ∈ rayEnd) :
    ∃ c ∈ rayEnd, |c-x| ≤ |y-x| ∧ Zs w c * (y-x) = Z w y - Z w x := by
  have h (a b : ℝ) (ha : a ∈ rayEnd) (hb : b ∈ rayEnd) (hab : a < b) :
      ∃ c ∈ rayEnd, a ≤ c ∧ c ≤ b ∧ Zs w c * (b-a) = Z w b - Z w a := by
    have hc : Continuous (Z w) :=
      continuous_iff_continuousAt.mpr fun s => (Z_space hw.1 s).continuousAt
    obtain ⟨c,hm,hc'⟩ := exists_hasDerivAt_eq_slope (Z w) (Zs w) hab hc.continuousOn
      (fun s _ => Z_space hw.1 s)
    exact ⟨c,⟨ha.1.trans hm.1.le,hm.2.le.trans hb.2⟩,hm.1.le,hm.2.le,
      (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hc'⟩
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · obtain ⟨c,hm,hl,hr,hc⟩ := h x y hx hy hxy
    refine ⟨c,hm,?_,hc⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr hxy.le)]
    linarith
  · subst y
    exact ⟨x,hx,le_rfl,by simp⟩
  obtain ⟨c,hm,hl,hr,hc⟩ := h y x hy hx hxy
  refine ⟨c,hm,?_,by linarith only [hc]⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hr),abs_of_nonpos (sub_nonpos.mpr hxy.le)]
  linarith

lemma contact (hv : Good v) (w : ℝ) :
    ∃ c : ℝ, Good w → 1/6 < Zs w c ∧ |c-root v| ≤ 6 * |Z w (root v)| ∧
      Zs w c * (root w - root v) = -Z w (root v) := by
  by_cases hw : Good w
  · obtain ⟨c,hc,hd,he⟩ := intermediate hw (on_ray hv) (on_ray hw)
    rw [(location hw).2,zero_sub] at he
    have hm := hw.2.2.2 c hc
    refine ⟨c,fun _ => ⟨hm,hd.trans ?_,he⟩⟩
    have h := congrArg abs he
    rw [abs_mul,abs_neg,abs_of_pos (by linarith : 0 < Zs w c)] at h
    linarith only [h,mul_le_mul_of_nonneg_right hm.le (abs_nonneg (root w - root v))]
  exact ⟨0,fun h => (hw h).elim⟩

def center (hv : Good v) (w : ℝ) := (contact hv w).choose

lemma center_limit (hv : Good v) : Tendsto (center hv) (𝓝 v) (𝓝 (root v)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((Z_param hv.1 (root v)).continuousAt.tendsto.abs).const_mul (6:ℝ)
  rw [(location hv).2,abs_zero,mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ h
  filter_upwards [good_near hv] with w hw
  rw [Real.dist_eq]
  exact ((contact hv w).choose_spec hw).2.1

lemma slice_limit {F : ℝ → ℝ → ℝ} {s : ℝ} {f : ℝ → ℝ}
    (h : ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (v,s))
    (t : Tendsto f (𝓝 v) (𝓝 s)) : Tendsto (fun w => F w (f w)) (𝓝 v) (𝓝 (F v s)) := by
  have hz : Tendsto (fun w => (w, f w)) (𝓝 v) (𝓝 (v,s)) :=
    (tendsto_id (α := ℝ)).prodMk_nhds t
  exact h.tendsto.comp hz

lemma z_limit (hv : Good v) :
    Tendsto (fun w => Zs w (center hv w)) (𝓝 v) (𝓝 (Zs v (root v))) :=
  slice_limit (F := Zs) (joint hv.1 (root v)) (center_limit hv)

lemma quotient (hv : Good v) (w : ℝ) (hw : Good w) :
    -_root_.slope (fun z => Z z (root v)) v w / Zs w (center hv w) = _root_.slope root v w := by
  have hh : 1/6 < Zs w (center hv w) := ((contact hv w).choose_spec hw).1
  have he : Zs w (center hv w) * (root w - root v) = -Z w (root v) :=
    ((contact hv w).choose_spec hw).2.2
  have hn : Zs w (center hv w) ≠ 0 := by linarith only [hh]
  rw [slope_def_field,slope_def_field,(location hv).2,sub_zero]
  rw [div_eq_iff hn,div_mul_eq_mul_div,mul_comm (root w-root v),he,neg_div]

theorem root_diff (hv : Good v) :
    HasDerivAt root (-(Zv v (root v) * v^4) / Zs v (root v)) v := by
  have hm : 0 < Zs v (root v) := lt_trans (by norm_num) (hv.2.2.2 _ (on_ray hv))
  have ha := (Z_param hv.1 (root v)).tendsto_slope.neg
  have hb : Tendsto (fun w => Zs w (center hv w)) (𝓝[≠] v) (𝓝 (Zs v (root v))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (z_limit hv)
  rw [hasDerivAt_iff_tendsto_slope]
  refine (ha.div hb hm.ne').congr' ?_
  filter_upwards [(good_near hv).filter_mono nhdsWithin_le_nhds] with w hw
  exact quotient hv w hw

end
end HeatKernel.FirstFoot.Witness
