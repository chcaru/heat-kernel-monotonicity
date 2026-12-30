/-
The same inner products in matching frames define a smooth lifted metric tensor.
-/
import PolarHeat.CoverTrivialization
import PolarHeat.SpeedTensor

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

namespace Pullback

variable {Y : Type} [TopologicalSpace Y] {p : Y → X} (h : IsLocalHomeomorph p)
open Set

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [g : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [gs : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

set_option maxHeartbeats 650000 in
def liftedMetric : letI := charts E h
    haveI := manifold E h
    ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y) := by
  letI := charts E h
  haveI := manifold E h
  refine { inner := fun y => g.g.inner (p y)
           symm := fun y => g.g.symm (p y)
           pos := fun y => g.g.pos (p y)
           isVonNBounded := fun y => g.g.isVonNBounded (p y)
           contMDiff := ?_ }
  obtain ⟨G,hG,hg⟩ := gs.exists_contMDiff
  have he : G = g.g.inner := by
    funext x
    ext v w
    exact (hg x v w).symm
  rw [he] at hG
  intro y
  rw [contMDiffAt_section]
  have hy := hG (p y)
  rw [contMDiffAt_section] at hy
  refine (hy.comp y (smooth E h y)).congr_of_eventuallyEq ?_
  filter_upwards [(patch E h y).open_source.mem_nhds (mem_chart_source E y)] with z hz
  have hs : z ∈ (chartAt E y).source := hz
  have hp := mem E h hz
  ext v w
  simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,
    Trivialization.linearMapAt_apply,hom_trivializationAt_baseSet,
    TangentBundle.trivializationAt_baseSet,hs,hp]
  have ht := congrArg (fun D : E →L[ℝ] E => g.g.inner (p z) (D v) (D w)) (frame E h y z hz)
  have h₁ := Trivialization.symmL_apply (R := ℝ)
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) y) (b := z) (by
      rw [TangentBundle.trivializationAt_baseSet];exact hs)
  have h₂ := Trivialization.symmL_apply (R := ℝ)
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) (p y)) (b := p z) (by
      rw [TangentBundle.trivializationAt_baseSet];exact hp)
  rw [← h₁,← h₁,← h₂,← h₂]
  exact ht
end Pullback
end
end PolarHeat.Riemann
