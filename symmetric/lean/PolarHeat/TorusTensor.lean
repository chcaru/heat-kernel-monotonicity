/-
The Euclidean inner product descends to a smooth Riemannian metric on the quotient.
-/
import PolarHeat.TorusFrame

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


variable [ChartedSpace E (Flat L)] {e g : OpenPartialHomeomorph (Flat L) E}
    {p : Flat L} {v : E}

namespace Atlas

variable [IsManifold 𝓘(ℝ,E) ∞ (Flat L)]

set_option maxHeartbeats 600000 in
def euclidean (h : Atlas L) :
    ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (fun x : Flat L => TangentSpace 𝓘(ℝ,E) x) where
  inner _ := (innerSL ℝ (E := E) : E →L[ℝ] E →L[ℝ] ℝ)
  symm _ _ _ := real_inner_comm _ _
  pos _ _ hv := real_inner_self_pos.2 hv
  isVonNBounded _ := (riemannianMetricVectorSpace E).isVonNBounded 0
  contMDiff := by
    intro a
    rw [contMDiffAt_section]
    refine (contMDiffAt_const (c := innerSL ℝ (E := E))).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E a).open_source.mem_nhds (mem_chart_source E a)] with z hz
    ext u v
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      h.tangentInv hz,Trivialization.linearMapAt_apply,hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet,hz]
    rfl

abbrev tensor (h : Atlas L) : RiemannianBundle (fun x : Flat L => TangentSpace 𝓘(ℝ,E) x) :=
  ⟨h.euclidean.toRiemannianMetric⟩


lemma smooth_tensor (h : Atlas L) :
    letI := h.tensor
    IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : Flat L => TangentSpace 𝓘(ℝ,E) x) := by
  letI := h.tensor
  exact ⟨h.euclidean.inner,h.euclidean.contMDiff,fun _ _ _ => rfl⟩

lemma continuous_tensor (h : Atlas L) :
    letI := h.tensor
    IsContinuousRiemannianBundle E (fun x : Flat L => TangentSpace 𝓘(ℝ,E) x) := by
  letI := h.tensor
  exact ⟨h.euclidean.inner,h.euclidean.contMDiff.continuous,fun _ _ _ => rfl⟩

end Atlas
end
end PolarHeat.Riemann.Torus
