/-
Lifting continuously differentiable curves to the Euclidean covering.
-/
import PolarHeat.TorusProjection
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


variable [ChartedSpace E (Flat L)] {e g : OpenPartialHomeomorph (Flat L) E}
    {p : Flat L} {v : E}

namespace Atlas



lemma lift_smooth (h : Atlas L) {γ : ℝ → E} (hc : Continuous γ)
    (hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 (proj L ∘ γ)) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ := by
  intro x
  have he := h.proj_lift (chart_mem_atlas E _) (mem_chart_source E (proj L (γ x)))
  have hb := (contMDiffAt_iff.mp (hs x)).2
  rw [modelWithCornersSelf_coe,Set.range_id,contDiffWithinAt_univ] at hb
  change ContDiffAt ℝ 1 (fun y => chartAt E (proj L (γ x)) (proj L (γ y))) x at hb
  have hd : ContDiffAt ℝ 1 γ x := by
    apply (hb.sub (contDiffAt_const (c := chartAt E (proj L (γ x)) (proj L (γ x)) - γ x))).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually he] with t ht
    simpa using (eq_sub_of_add_eq ht.symm)
  exact contMDiffAt_iff.mpr ⟨hc.continuousAt,hd.contDiffWithinAt⟩


lemma lift_path (h : Atlas L) {γ : ℝ → Flat L} (hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ) :
    ∃ c : ℝ → E, proj L ∘ c = γ ∧ ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 c := by
  obtain ⟨x,hx⟩ := (show Function.Surjective (proj L) from QuotientAddGroup.mk_surjective) (γ 0)
  obtain ⟨c,⟨_,hc⟩,_⟩ := (projection L).existsUnique_continuousMap_lifts
    (⟨γ,hs.continuous⟩ : C(ℝ,Flat L)) 0 x hx
  exact ⟨c,hc,h.lift_smooth c.continuous (hc.symm ▸ hs)⟩

end Atlas
end
end PolarHeat.Riemann.Torus
