/-
A local homeomorphism to a smooth manifold lifts each chart at its own center.
-/
import PolarHeat.SymmetricManifold
import PolarHeat.PolarCoverModel

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

namespace Pullback

variable {Y : Type} [TopologicalSpace Y] {p : Y → X} (h : IsLocalHomeomorph p)
open Set

def patch (y : Y) := (h.localInverseAt y).symm.trans (chartAt E (p y))

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma forward (y : Y) :
    (patch E h y : Y → E) = chartAt E (p y) ∘ p := by
  simp [patch]

abbrev charts : ChartedSpace E Y where
  atlas := range (patch E h)
  chartAt := patch E h
  mem_chart_source y := by
    refine ⟨h.self_mem_localInverseAt_target,?_⟩
    change (h.localInverseAt y).symm y ∈ (chartAt E (p y)).source
    rw [h.localInverseAt_symm]
    exact mem_chart_source E _
  chart_mem_atlas y := ⟨y,rfl⟩

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma backward (y : Y) {u : E} (hu : u ∈ (patch E h y).target) :
    p ((patch E h y).symm u) = (chartAt E (p y)).symm u :=
  h.apply_localInverseAt_of_mem hu.2

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma transition (y z : Y) {u : E} (hu : u ∈ (patch E h y).target) :
    (patch E h z ∘ (patch E h y).symm) =ᶠ[𝓝 u]
      (chartAt E (p z) ∘ (chartAt E (p y)).symm) := by
  filter_upwards [(patch E h y).open_target.mem_nhds hu] with w hw
  simp only [forward,Function.comp_apply,backward E h y hw]

variable [IsManifold 𝓘(ℝ,E) ∞ X]

omit [FiniteDimensional ℝ E] in
theorem manifold : letI := charts E h
    IsManifold 𝓘(ℝ,E) ∞ Y := by
  letI := charts E h
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ u hu
  have ha : u ∈ (patch E h a).target := hu.1.1
  have hb : (patch E h a).symm u ∈ (patch E h b).source := hu.1.2
  have hc : (chartAt E (p a)).symm u ∈ (chartAt E (p b)).source := by
    rw [← backward E h a ha]
    have ht : (h.localInverseAt b).symm ((patch E h a).symm u) ∈
        (chartAt E (p b)).source := hb.2
    rwa [h.localInverseAt_symm] at ht
  have hx : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E (p a)).symm u :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E (p a)).open_target.mem_nhds ha.1)
  have hy : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E (p b)) ((chartAt E (p a)).symm u) :=
    contMDiffOn_chart.contMDiffAt ((chartAt E (p b)).open_source.mem_nhds hc)
  exact ((contMDiffAt_iff_contDiffAt.mp (hy.comp u hx)).congr_of_eventuallyEq
    (transition E h a b ha)).contDiffWithinAt
end Pullback
end
end PolarHeat.Riemann
