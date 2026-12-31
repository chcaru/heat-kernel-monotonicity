/-
On the given tensor, the ordinary point-source problem has exactly one positive-time solution, independent of the choice of metric torsion-free connection.
-/
import PolarHeat.TensorManifoldOrder
import PolarHeat.LeviPointSources
import PolarHeat.SymmetricKernel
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

variable [FiniteDimensional ℝ E] (r : Symmetries E X)
include r

open ProductMetric PDE Levi FlatBlocks

theorem unique_source :
    letI := intrinsic E X
    letI := borel X
    (∃ C : Connection E X, IsLevi C) ∧
    ∃ (μ : Measure X) (K : ℝ → X → X → ℝ), ProbabilityVolume E μ ∧
      (∀ t, 0 < t → ∀ x y, 0 < K t x y) ∧
      (∀ C : Connection E X, IsLevi C → ∀ o, PointHeat C μ o (fun t => K t o)) ∧
      (∀ (C : Connection E X) (ν : Measure X) (o : X) (u : ℝ → X → ℝ),
        IsLevi C → ProbabilityVolume E ν → PointHeat C ν o u →
          ν = μ ∧ ∀ t, 0 < t → u t = K t o) := by
  letI := intrinsic E X
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  have s := symmetric r
  letI := s.distance
  obtain ⟨⟨μ,K,k⟩,f⟩ := s.kernel
  refine ⟨⟨cov E X,exists_levi⟩,μ,K,k.volume,fun _ ht => k.positive ht,
    fun _ c o => c.point_heat.mpr (k.delta.2 o),?_⟩
  intro C ν o u c v g
  obtain ⟨L,l,rfl⟩ := (c.point_heat.mp g).extend s v
  obtain ⟨he,hu⟩ := f _ _ _ _ l k
  exact ⟨he,fun t ht => congrFun (hu t ht) o⟩

end TensorIsometry
end
end PolarHeat.Riemann
