/-
For a C¹ profile on a line, failure of monotonicity is visible on a nonempty open interval in the interior.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set Filter
open scoped Topology ContDiff

namespace PolarHeat.Riemann.Affine

theorem slope_test {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) :
    ¬AntitoneOn f (Icc (0:ℝ) 1) ↔
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      ∀ u ∈ Ioo a b, ∃ d, 0 < d ∧ HasDerivAt f d u := by
  constructor
  · intro hn
    have hd := h.differentiable (by simp)
    have hh : ∃ u ∈ Ioo (0:ℝ) 1, 0 < deriv f u := by
      by_contra! hc
      exact hn (antitoneOn_of_deriv_nonpos (convex_Icc _ _) h.continuous.continuousOn
        hd.differentiableOn (by rwa [interior_Icc]))
    obtain ⟨u,hu,he⟩ := hh
    obtain ⟨l,r,hl,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((h.continuous_deriv le_rfl).continuousAt.preimage_mem_nhds (Ioi_mem_nhds he))
    obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hu.1 hl.1)
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hu.2 hl.2)
    refine ⟨a,b,(le_max_left _ _).trans_lt ha,ha'.trans hb,hb'.trans_le (min_le_left _ _),?_⟩
    intro v hv
    exact ⟨_,hr ⟨((le_max_right _ _).trans_lt ha).trans hv.1,
      hv.2.trans (hb'.trans_le (min_le_right _ _))⟩,(hd v).hasDerivAt⟩
  · rintro ⟨a,b,ha,hab,hb,hg⟩ hc
    obtain ⟨x,hx,hx'⟩ := exists_between hab
    obtain ⟨d,hp,hd⟩ := hg x ⟨hx,hx'⟩
    have he := hc.derivWithin_nonpos (x:=x)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (ha.trans hx) (hx'.trans hb)),hd.deriv] at he
    exact hp.not_ge he

end PolarHeat.Riemann.Affine
