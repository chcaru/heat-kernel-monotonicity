/-
No downward crossing of nearby rays gives a unique continuous horizontal cut.
-/
import FirstFoot.ContourImplicit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open Set MeasureTheory
open scoped Interval

namespace Contour

abbrev Heights := Set.Ioo 0 π

def Directed (a : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ ⦃x y u⦄, x < y → |u| < t → u < a x → a y < u → False

namespace Directed

variable {a : ℝ → ℝ} {t x y : ℝ} (h : Directed a t)
include h

theorem right (hx : |a x| < t) (hxy : x < y) : a x ≤ a y := by
  by_contra! he
  obtain ⟨u,hu,hv⟩ := exists_between (max_lt he (abs_lt.mp hx).1)
  exact h hxy (abs_lt.mpr ⟨(max_lt_iff.mp hu).2,
    hv.trans (abs_lt.mp hx).2⟩) hv (max_lt_iff.mp hu).1

theorem left (hy : |a y| < t) (hxy : x < y) : a x ≤ a y := by
  by_contra! he
  obtain ⟨u,hu,hv⟩ := exists_between (lt_min he (abs_lt.mp hy).2)
  exact h hxy (abs_lt.mpr ⟨(abs_lt.mp hy).1.trans hu,(lt_min_iff.mp hv).2⟩)
    (lt_min_iff.mp hv).1 hu

end Directed

structure Cut (a : ℝ → ℝ) (z : ℝ) : Prop where
  zero : a z = 0
  left : ∀ x, x < z → a x < 0
  right : ∀ x, z < x → 0 < a x

namespace Cut

variable {a : ℝ → ℝ} {z : ℝ} (h : Cut a z)
include h

theorem neg {x : ℝ} (hx : a x < 0) : x < z := by
  rcases lt_trichotomy x z with hh|hh|hh
  · exact hh
  · exact (hx.ne (hh ▸ h.zero)).elim
  exact (hx.not_ge (h.right x hh).le).elim

theorem pos {x : ℝ} (hx : 0 < a x) : z < x := by
  rcases lt_trichotomy x z with hh|hh|hh
  · exact (hx.not_ge (h.left x hh).le).elim
  · exact (hx.ne' (hh ▸ h.zero)).elim
  exact hh

end Cut

structure Rays (F : ℂ → ℂ) (a : ℝ → ℝ → ℝ) : Prop where
  phase : ∀ x t, t ∈ Heights → ∃ r : ℝ, 0 < r ∧
    (F (pt x t)).re = r*cos (a x t) ∧ (F (pt x t)).im = r*sin (a x t)
  cont : ∀ x t, t ∈ Heights → ContinuousAt (fun p : ℝ × ℝ => a p.1 p.2) (x,t)
  span : ∀ t ∈ Heights, ∃ x y : ℝ, a x t < 0 ∧ 0 < a y t
  direct : ∀ t ∈ Heights, Directed (fun x => a x t) t

namespace Rays

variable {F : ℂ → ℂ} {a : ℝ → ℝ → ℝ} (h : Rays F a) {t : ℝ} (ht : t ∈ Heights)
include h ht

theorem across : Continuous fun x => a x t :=
  continuous_iff_continuousAt.mpr fun x =>
    (h.cont x t ht).comp (f := fun y => (y,t)) (continuousAt_id.prodMk_nhds continuousAt_const)

theorem up (x : ℝ) : ContinuousAt (a x) t :=
  (h.cont x t ht).comp (f := fun y => (x,y)) (continuousAt_const.prodMk_nhds continuousAt_id)

theorem both : ∃ x y, x < y ∧ a x t < 0 ∧ 0 < a y t := by
  obtain ⟨x,y,hx,hy⟩ := h.span t ht
  refine ⟨x,y,?_,hx,hy⟩
  rcases lt_trichotomy x y with he|he|he
  · exact he
  · subst y
    exact (hx.asymm hy).elim
  exact (h.direct t ht he (by rw [abs_zero]; exact ht.1) hy hx).elim

theorem not_flat (hf : Differentiable ℂ F)
    {x y : ℝ} (hxy : x < y) (hx : a x t = 0) (hy : a y t = 0) : False := by
  obtain ⟨u,hu⟩ := nonempty_Ioo.mpr hxy
  let b := fun r : ℝ => (F (pt r t)).im
  have ha : AnalyticOnNhd ℝ b univ := by
    intro r _
    have he : Differentiable ℂ (fun z => F (z+t*Complex.I)) := by fun_prop
    exact (he.analyticAt (r:ℂ)).im_ofReal
  have hu' : b =ᶠ[𝓝 u] (fun _ => 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    obtain ⟨r,_,_,hr⟩ := h.phase v t ht
    have hm := (h.direct t ht).right (x := x) (by simp [hx,ht.1]) hv.1
    have hn := (h.direct t ht).left (y := y) (by simp [hy,ht.1]) hv.2
    change (F (pt v t)).im = 0
    rw [hr,show a v t = 0 by linarith,sin_zero,mul_zero]
  have he := ha.eq_of_eventuallyEq analyticOnNhd_const hu'
  obtain ⟨x',y',hlt,hl,hr⟩ := h.both ht
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hr pi_pos)
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc hlt.le (h.across ht).continuousOn
    (show w ∈ Set.Icc (a x' t) (a y' t) from ⟨(hl.trans hw).le,(lt_min_iff.mp hw').1.le⟩)
  obtain ⟨r,hp,_,hi⟩ := h.phase z t ht
  have : 0 < b z := by
    unfold b
    change a z t = w at hz
    rw [hi,hz]
    exact mul_pos hp (sin_pos_of_pos_of_lt_pi hw (lt_min_iff.mp hw').2)
  rw [he] at this
  exact lt_irrefl _ this

theorem cut (hf : Differentiable ℂ F) :
    ∃ z, Cut (fun x => a x t) z := by
  obtain ⟨x,y,hxy,hx,hy⟩ := h.both ht
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc hxy.le (h.across ht).continuousOn
    (show 0 ∈ Icc (a x t) (a y t) from ⟨hx.le,hy.le⟩)
  change a z t = 0 at hz
  have hs : |a z t| < t := by simp [hz,ht.1]
  refine ⟨z,hz,fun w hw => ?_,fun w hw => ?_⟩
  · have he := (h.direct t ht).left hs hw
    exact lt_of_le_of_ne (he.trans_eq hz) fun hh => h.not_flat ht hf hw hh hz
  have he := (h.direct t ht).right hs hw
  exact lt_of_le_of_ne (hz.symm.trans_le he) fun hh => h.not_flat ht hf hw hz hh.symm

theorem stable {z : ℝ → ℝ} (hz : ∀ t ∈ Heights, Cut (fun x => a x t) (z t)) :
    ContinuousAt z t := by
  refine tendsto_order.mpr ⟨fun u hu => ?_,fun u hu => ?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds ht,
      (h.up ht u).tendsto.eventually (eventually_lt_nhds ((hz _ ht).left u hu))] with s hs he
    exact (hz s hs).neg he
  filter_upwards [isOpen_Ioo.mem_nhds ht,
    (h.up ht u).tendsto.eventually (eventually_gt_nhds ((hz _ ht).right u hu))] with s hs he
  exact (hz s hs).pos he

end Rays

end Contour

end
end HeatKernel.FirstFoot
