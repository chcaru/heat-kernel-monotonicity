/-
Construct and identify the density with respect to ordinary Riemannian volume on the intrinsic space.
-/
import PolarHeat.IntrinsicPointHeat
import PolarHeat.SourceVolume
import PolarHeat.UnconnectedVolume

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

theorem ordinary_source :
    letI := intrinsic E X
    letI := borel X
    (∃ C : Connection E X, IsLevi C) ∧
    ∃ (μ : Measure X) (K : ℝ → X → X → ℝ), Volume.Raw E μ ∧
      (∀ t, 0 < t → ∀ x y, 0 < K t x y) ∧
      (∀ C : Connection E X, IsLevi C → ∀ o, PointHeat C μ o (fun t => K t o)) ∧
      (∀ (C : Connection E X) (ν : Measure X) (o : X) (u : ℝ → X → ℝ),
        IsLevi C → Volume.Raw E ν → PointHeat C ν o u →
          ν = μ ∧ ∀ t, 0 < t → u t = K t o) := by
  letI := intrinsic E X
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨c,μ,K,m,hp,h,u⟩ := unique_source r
  obtain ⟨α,a⟩ := Components.raw E X
  let B := α.real Set.univ
  have hb : 0 < B := a.mass
  refine ⟨c,α,(fun t x y => B⁻¹ * K t x y),a,
    fun _ ht x y => mul_pos (inv_pos.mpr hb) (hp _ ht x y),
    fun C hc o => a.ordinary m hc (h C hc o),?_⟩
  intro C β o w hc b hw
  obtain rfl := b.unique a
  have he := (u C μ o _ hc m ((b.source m hc).mp hw)).2
  refine ⟨rfl,fun t ht => funext fun y => ?_⟩
  exact (inv_mul_cancel_left₀ hb.ne' _).symm.trans (congrArg (B⁻¹ * ·) (congrFun (he t ht) y))

end TensorIsometry
end
end PolarHeat.Riemann
