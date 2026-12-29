/-
In the quotient atlas transition maps are smooth, with differential the identity.
-/
import PolarHeat.TorusAtlas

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

omit [InnerProductSpace ℝ E] h in
lemma section_proj (H : Atlas L) (he : e ∈ atlas E (Flat L)) (hp : p ∈ e.source) :
    proj L (e p) = p := by
  rw [← H e he (e.map_source hp),e.left_inv hp]

omit [InnerProductSpace ℝ E] in
lemma transition (he : e ∈ atlas E (Flat L)) (hg : g ∈ atlas E (Flat L))
    (hv : v ∈ e.target) (hu : e.symm v ∈ g.source) :
    ∀ᶠ z in 𝓝 v, g (e.symm z) = z + (g (e.symm v) - v) := by
  have hc := e.symm.continuousAt hv
  apply translation (L := L) ((g.continuousAt hu).comp hc) continuousAt_id
  filter_upwards [e.open_target.mem_nhds hv,hc.eventually (g.open_source.mem_nhds hu)]
    with z hz hz'
  exact (h.section_proj hg hz').trans (h e he hz)

lemma changeAt (he : e ∈ atlas E (Flat L)) (hg : g ∈ atlas E (Flat L))
    (hv : v ∈ e.target) (hu : e.symm v ∈ g.source) :
    ContDiffAt ℝ ∞ (g ∘ e.symm) v ∧
      fderiv ℝ (g ∘ e.symm) v = ContinuousLinearMap.id ℝ E := by
  have h' : g ∘ e.symm =ᶠ[𝓝 v] fun z => z + (g (e.symm v) - v) :=
    h.transition he hg hv hu
  refine ⟨(contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq h',?_⟩
  rw [h'.fderiv_eq]
  exact ((hasFDerivAt_id v).add_const _).fderiv

lemma smooth : IsManifold 𝓘(ℝ,E) ∞ (Flat L) := by
  refine isManifold_of_contDiffOn _ _ _ fun e g he hg v hv => ?_
  exact (h.changeAt he hg hv.1.1 hv.1.2).1.contDiffWithinAt

end Atlas
end
end PolarHeat.Riemann.Torus
