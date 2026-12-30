/-
The tangent transition operators upstairs and downstairs agree in the lifted charts.
-/
import PolarHeat.PullbackProjection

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

omit [InnerProductSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
lemma mem {y z : Y} (hz : z ∈ (patch E h y).source) :
    p z ∈ (chartAt E (p y)).source := by
  have ht : (h.localInverseAt y).symm z ∈ (chartAt E (p y)).source := hz.2
  rwa [h.localInverseAt_symm] at ht

theorem frame (y z : Y) (hz : z ∈ (patch E h y).source) :
    letI := charts E h
    haveI := manifold E h
    (show E →L[ℝ] E from (trivializationAt E (TangentSpace 𝓘(ℝ,E)) y).symmL ℝ z) =
      (trivializationAt E (TangentSpace 𝓘(ℝ,E)) (p y)).symmL ℝ (p z) := by
  letI := charts E h
  haveI := manifold E h
  have hs : z ∈ (chartAt E y).source := hz
  rw [TangentBundle.symmL_trivializationAt_eq_core hs,
    TangentBundle.symmL_trivializationAt_eq_core (mem E h hz),
    tangentBundleCore_coordChange_achart,tangentBundleCore_coordChange_achart,
    modelWithCornersSelf_coe,range_id,fderivWithin_univ,fderivWithin_univ]
  have he := (transition E h y z ((patch E h y).map_source hz)).fderiv_eq (𝕜 := ℝ)
  refine he.trans ?_
  rw [show patch E h y z = chartAt E (p y) (p z) from congrFun (forward E h y) z]
  rfl
end Pullback
end
end PolarHeat.Riemann
