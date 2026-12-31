/-
On a compact manifold the initial-value and Dirac-source characterizations agree, and each determines a unique normalized heat kernel.
-/
import PolarHeat.CompactKernel
import PolarHeat.DeltaEquivalence
import PolarHeat.VolumeNormalization

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable {K : ℝ → X → X → ℝ}

theorem compact_heat [Nonempty X] :
    (∃ (μ : Measure X) (L : ℝ → X → X → ℝ), HeatKernel E μ L) ∧
    (∀ (ν σ : Measure X) (F G : ℝ → X → X → ℝ), HeatKernel E ν F → HeatKernel E σ G →
      ν = σ ∧ ∀ t, 0 < t → F t = G t) := by
  obtain ⟨ν,h⟩ := Volume.probability_exists E X
  letI := h.1
  obtain ⟨L,k⟩ := Diffusion.PointFlow.exists_classical h
  exact ⟨⟨ν,L,k⟩,fun _ _ _ _ k l => k.identify l⟩

theorem compact_delta_iff :
    FundamentalSolution E μ K ↔ HeatKernel E μ K := by
  refine ⟨?_,HeatKernel.delta⟩
  rintro ⟨v,u⟩
  letI := v.1
  letI := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  obtain ⟨L,k⟩ := Diffusion.PointFlow.exists_classical v
  exact k.replace_kernel (fun _ ht => funext fun o => funext fun x =>
    ((u o).identify k v ht x).symm)

end
end PolarHeat.Riemann
