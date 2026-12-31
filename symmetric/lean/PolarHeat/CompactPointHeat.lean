/-
The compact manifold needs only its tensor and its smooth structure. Construct the fundamental solution and identify arbitrary sources using a metric torsion-free connection.
-/
import PolarHeat.MetricFromTensor
import PolarHeat.CompactDeltaKernel
import PolarHeat.LeviPointSources
import PolarHeat.CompactPositivity

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace TensorIsometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [FiniteDimensional ℝ E]

open Levi

theorem compact_source :
    letI := intrinsic E X
    letI := borel X
    (∃ C : Connection E X, IsLevi C) ∧
    ∃ (μ : Measure X) (K : ℝ → X → X → ℝ), HeatKernel E μ K ∧
      (∀ t, 0 < t → ∀ x y, 0 < K t x y) ∧
      (∀ C : Connection E X, IsLevi C → ∀ o, PointHeat C μ o (fun t => K t o)) ∧
      (∀ (C : Connection E X) (ν : Measure X) (o : X) (u : ℝ → X → ℝ),
        IsLevi C → ProbabilityVolume E ν → PointHeat C ν o u →
          ν = μ ∧ ∀ t, 0 < t → u t = K t o) := by
  letI := intrinsic E X
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI := agrees (E:=E) (X:=X)
  obtain ⟨μ,K,k⟩ := (compact_heat (E:=E) (X:=X)).1
  refine ⟨⟨cov E X,exists_levi⟩,μ,K,k,fun _ ht => k.positive ht,
    fun _ c o => c.point_heat.mpr (k.delta.2 o),?_⟩
  intro C ν o u c v g
  exact ⟨v.unique k.volume,fun _ ht => funext fun x =>
    (c.point_heat.mp g).identify k v ht x⟩

theorem compact_point :
    letI := intrinsic E X
    letI := borel X
    ∀ {C : Connection E X}, IsLevi C → ∀ {μ : Measure X} {K : ℝ → X → X → ℝ}, ProbabilityVolume E μ →
      ((∀ o, PointHeat C μ o (fun t => K t o)) ↔ HeatKernel E μ K) := by
  letI := intrinsic E X
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI := agrees (E:=E) (X:=X)
  intro C h μ K v
  rw [← compact_delta_iff]
  exact ⟨fun g => ⟨v,fun o => h.point_heat.mp (g o)⟩,
    fun k o => h.point_heat.mpr (k.2 o)⟩

end TensorIsometry

end
end PolarHeat.Riemann
