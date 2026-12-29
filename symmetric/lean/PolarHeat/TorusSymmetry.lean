/-
The reflection through every point is smooth with differential minus identity.
-/
import PolarHeat.TorusProjection
import PolarHeat.IntrinsicVolume

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


variable [ChartedSpace E (Flat L)] {e g : OpenPartialHomeomorph (Flat L) E}
    {p : Flat L} {v : E}

namespace Atlas

def reflection (p : Flat L) : Flat L ≃ᵢ Flat L where
  toFun z := p + p - z
  invFun z := p + p - z
  left_inv _ := sub_sub_cancel _ _
  right_inv _ := sub_sub_cancel _ _
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro a b
    rw [dist_eq_norm,sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm]

omit [InnerProductSpace ℝ E] in
lemma reflected (h : Atlas L) (p x : Flat L) :
    let e := chartAt E x
    let g := chartAt E (reflection p x)
    ∃ a : E, (g ∘ reflection p ∘ e.symm) =ᶠ[𝓝 (e x)] fun z => a - z := by
  intro e g
  have ht := e.map_source (mem_chart_source E x)
  obtain ⟨a,ha⟩ := (show Function.Surjective (proj L) from QuotientAddGroup.mk_surjective) (p + p)
  have hs : proj L (a - e x) ∈ g.source := by
    rw [map_sub,ha,h.section_proj (chart_mem_atlas E x) (mem_chart_source E x)]
    exact mem_chart_source E _
  have hu : ContinuousAt (fun z : E => a - z) (e x) :=
    continuousAt_const.sub continuousAt_id
  refine ⟨a + (g (proj L (a - e x)) - (a - e x)),?_⟩
  filter_upwards [e.open_target.mem_nhds ht, hu.eventually
    (h.proj_lift (chart_mem_atlas E _) hs)] with z hz hq
  change g (p + p - e.symm z) = _
  rw [h e (chart_mem_atlas E _) hz,← ha,← map_sub,hq]
  abel


lemma symmetries (h : Atlas L) : GloballySymmetric E (Flat L) := by
  intro x
  have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (reflection x) := by
    intro y
    obtain ⟨a,ha⟩ := h.reflected x y
    refine contMDiffAt_iff.mpr ⟨(reflection x).continuous.continuousAt,?_⟩
    exact ((contDiffAt_const.sub contDiffAt_id).congr_of_eventuallyEq ha).contDiffWithinAt
  refine ⟨reflection x,add_sub_cancel_right x x,fun _ => sub_sub_cancel _ _,hs,?_⟩
  intro v
  rw [mfderiv,if_pos (hs x |>.mdifferentiableAt (by simp)),
    modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  obtain ⟨a,ha⟩ := h.reflected x x
  change fderiv ℝ (chartAt E (reflection x x) ∘ reflection x ∘ (chartAt E x).symm)
    (chartAt E x x) v = _
  rw [ha.fderiv_eq]
  have he : fderiv ℝ (fun z => a - z) (chartAt E x x) = -(ContinuousLinearMap.id ℝ E) :=
    ((hasFDerivAt_id (chartAt E x x)).const_sub a).fderiv
  rw [he]
  rfl

end Atlas
end
end PolarHeat.Riemann.Torus
