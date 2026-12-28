/-
A positive multiple of the two trace slopes on a full small triangle at the initial positive time.
-/
import ClassicalGroups.TraceProfile
import ClassicalGroups.PoleSeed

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

def radius (x y : ℝ) := x^2 + 3*y^2

theorem radius_nn (x y : ℝ) : 0 ≤ radius x y := by unfold radius; positivity

theorem control {f d : ℝ → ℝ} (hd : ∀ s, HasDerivAt f (d s) s) (h0 : f 0 = 0)
    {c r : ℝ} (hs : 0 ≤ r) (hb : ∀ s ∈ Set.Ioo 0 r, d s ≤ -c) : c*r ≤ -f r := by
  rcases hs.eq_or_lt with rfl|hr
  · simp [h0]
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  obtain ⟨s,hss,he⟩ := exists_hasDerivAt_eq_slope f d hr hc.continuousOn (fun s _ => hd s)
  have h := hb s hss
  rw [he,h0,sub_zero,sub_zero,div_le_iff₀ hr] at h
  linarith

theorem seed_estimate (ht : 0 < t) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ x y, cell true x y → radius x y < r →
      c * g x y ≤ -dx heat t x y ∧ c * k x y ≤ -dy heat t x y := by
  obtain ⟨hx,hy⟩ := initial_second ht
  obtain ⟨d,hd,hd'⟩ := exists_between
    (lt_min (neg_pos.mpr hx) (neg_pos.mpr hy))
  have he : ∀ᶠ p : Angles in 𝓝 (0,0),
      dx (dx heat) t p.1 p.2 < -d ∧ dy (dy heat) t p.1 p.2 < -d :=
    ((hxx_cont ht).continuousAt (x := (0,0)) |>.eventually (gt_mem_nhds
      (show dx (dx heat) t 0 0 < -d by linarith [lt_min_iff.mp hd' |>.1]))).and
      ((hyy_cont ht).continuousAt (x := (0,0)) |>.eventually (gt_mem_nhds
        (show dy (dy heat) t 0 0 < -d by linarith [lt_min_iff.mp hd' |>.2])))
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨d/6,r^2,by positivity,by positivity,fun x y h hxy => ?_⟩
  unfold radius at hxy
  have hx' := cell_x h
  have hy' := h.1
  have hx : x < r := by nlinarith [sq_nonneg y]
  have hy : y < r := by nlinarith [sq_nonneg x]
  have hin (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u ≤ x) (hb : v ≤ y) :
      (u,v) ∈ Metric.ball ((0,0):Angles) r := by
    simp [Metric.mem_ball,Prod.dist_eq,abs_of_nonneg hu,abs_of_nonneg hv,
      ha.trans_lt hx,hb.trans_lt hy]
  constructor
  · have h1 := control (fun s => hxd ht s y) (dx_zero ht y) (c := d) hx' (fun s hs =>
      (hh (hin s y hs.1.le hy' hs.2.le le_rfl)).1.le)
    nlinarith [(g_control h).2]
  · have h1 := control (hyd ht x) (dy_zero ht x) (c := d) hy' (fun s hs =>
      (hh (hin x s hx' hs.1.le le_rfl hs.2.le)).2.le)
    nlinarith [(k_control h).2]
end
end HeatKernel.FirstFoot.Triangle
