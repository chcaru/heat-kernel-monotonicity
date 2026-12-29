/-
The lattice projection is smooth with differential the identity in all lift coordinates.
-/
import PolarHeat.TorusSmooth

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


variable [ChartedSpace E (Flat L)] {e g : OpenPartialHomeomorph (Flat L) E}
    {p : Flat L} {v : E}

namespace Atlas
variable (h : Atlas L)
include h


omit [InnerProductSpace ℝ E] in
lemma proj_lift (he : e ∈ atlas E (Flat L)) (hv : proj L v ∈ e.source) :
    ∀ᶠ z in 𝓝 v, e (proj L z) = z + (e (proj L v) - v) := by
  have hc := (projection L).continuous.continuousAt (x := v)
  apply translation (L := L) ((e.continuousAt hv).comp hc) continuousAt_id
  filter_upwards [hc.eventually (e.open_source.mem_nhds hv)] with z hz
  exact h.section_proj he hz

lemma proj_smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (proj L) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(projection L).continuous.continuousAt,?_⟩
  have he := h.proj_lift (chart_mem_atlas E _) (mem_chart_source E (proj L x))
  change ContDiffWithinAt ℝ ∞ (fun y => chartAt E (proj L x) (proj L y)) _ x
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq he).contDiffWithinAt

lemma proj_deriv (x : E) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (proj L) x = ContinuousLinearMap.id ℝ E := by
  rw [mfderiv,if_pos (h.proj_smooth x |>.mdifferentiableAt (by simp)),
    modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  have he := h.proj_lift (chart_mem_atlas E _) (mem_chart_source E (proj L x))
  change fderiv ℝ (fun y => chartAt E (proj L x) (proj L y)) x = _
  rw [Filter.EventuallyEq.fderiv_eq he]
  exact ((hasFDerivAt_id x).add_const _).fderiv

end Atlas
end
end PolarHeat.Riemann.Torus
