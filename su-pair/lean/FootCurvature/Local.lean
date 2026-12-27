/-
One neighborhood of the endpoint controls the two crossings for every
small enough displacement, at a fixed time of positive acceleration.
-/
import FootCurvature.Branches

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians

variable {d : ℕ} {t T y r : ℝ}
variable {w u : ℝ}
variable {a b v : ℝ}
variable {c δ : ℝ} {F G : ℝ → ℝ}

theorem past (hG : StrictAntiOn G (Set.Icc 0 δ))
    (hdv : ∀ x, HasDerivAt F (G x) x) (hc : c ∈ Set.Ioo (0:ℝ) δ)
    (hg : G c < 0) (hf : F c < 0) : G δ < 0 ∧ F δ < 0 := by
  have hn (x) (hx : x ∈ Set.Icc c δ) : G x < 0 :=
    (hG.antitoneOn ⟨hc.1.le,hc.2.le⟩ ⟨hc.1.le.trans hx.1,hx.2⟩ hx.1).trans_lt hg
  have hm : StrictAntiOn F (Set.Icc c δ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun x _ => (hdv x).continuousAt.continuousWithinAt)
    intro x hx
    rw [(hdv x).deriv]
    exact hn x (interior_subset hx)
  have ht : δ ∈ Set.Icc c δ := ⟨hc.2.le,le_rfl⟩
  exact ⟨hn _ ht,(hm ⟨le_rfl,hc.2.le⟩ ht hc.2).trans hf⟩

theorem start (hd : 2 ≤ d) (ht : 0 < t) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < backwards d t u 0 := by
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have hy : Tendsto (fun u : ℝ => projection d-u) (𝓝[>] 0) (𝓝 (projection d)) := by
    simpa only [sub_zero] using
      (show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_sub
        (projection d)
  have hn := ((continuous_edge d ht).tendsto _).comp hy
  filter_upwards [Ioo_mem_nhdsGT hp,hn.eventually (gt_mem_nhds (edge_neg hd ht))] with u hu he
  rw [backwards,sub_zero,at_end d ht (sub_pos.mpr hu.2) (by linarith [hu.1])]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (sub_lt_self _ hu.1)) he

theorem critical_pos (hd : 2 ≤ d) (ht : 0 < t) (hb : 0 < bend d t (projection d) 1) :
    0 < critical d t := div_pos (neg_pos.mpr (edge_neg hd ht)) hb

theorem local_roots (hd : 2 ≤ d) (ht : 0 < t) (hb : 0 < bend d t (projection d) 1) :
    ∃ δ ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∃ a b, Pattern (jump d t u) (backwards d t u) δ a b := by
  obtain ⟨δ,hδ,hdv⟩ := block d ht hb
  let w := 3*critical d t
  have hc := critical_pos hd ht hb
  have hw : 0 < w := by unfold w; positivity
  have he : 2*critical d t < w := by unfold w; linarith
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := hu.const_mul w
  rw [mul_zero] at hl
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hdv,start hd ht,dip hd ht hb hw he,self_mem_nhdsWithin,
    hl.eventually (gt_mem_nhds hδ.1)] with u hG hs hh hu hl
  have hneg := past hG (jump_deriv d ht u) ⟨mul_pos hw hu,hl⟩ hh.1 hh.2
  exact roots hδ.1 hG (fun x _ => (back_deriv d ht u x).continuousAt.continuousWithinAt)
    (jump_deriv d ht u) (by simp [jump]) hs hneg.1 hneg.2

end
end HeatKernel.FirstFoot.FootCurvature
