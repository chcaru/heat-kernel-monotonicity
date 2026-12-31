/-
Existence, uniqueness and component support for the kernel density against ordinary Riemannian volume.
-/
import PolarHeat.SourceVolume
import PolarHeat.CompactHeatExistence

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

open Levi

theorem ordinary [Nonempty X] :
    letI := Manifold.metrizableSpace 𝓘(ℝ,E) X
    letI := TopologicalSpace.metrizableSpaceMetric X
    letI := borel X
    (∃ C : Connection E X, IsLevi C) ∧
    ∃ (α μ : Measure X) (H K : ℝ → X → X → ℝ),
      Volume.Raw E α ∧ 0 < α.real Set.univ ∧ ProbabilityVolume E μ ∧
      μ = (α Set.univ)⁻¹ • α ∧
      (∀ C : Connection E X, IsLevi C → ∀ o,
        PointHeat C α o (fun t => H t o) ∧ PointHeat C μ o (fun t => K t o)) ∧
      (∀ t, 0 < t → ∀ x y, K t x y = α.real Set.univ * H t x y) ∧
      (∀ (C : Connection E X) (β : Measure X) (o : X) (u : ℝ → X → ℝ),
        IsLevi C → Volume.Raw E β → PointHeat C β o u →
          β = α ∧ ∀ t, 0 < t → u t = H t o) ∧
      (∀ t, 0 < t → ∀ x y, (y ∈ connectedComponent x → 0 < H t x y) ∧
        (y ∉ connectedComponent x → H t x y = 0)) := by
  letI := Manifold.metrizableSpace 𝓘(ℝ,E) X
  letI := TopologicalSpace.metrizableSpaceMetric X
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨c,μ,K,k,h,u,p⟩ := kernel (X:=X) (E:=E)
  obtain ⟨α,a⟩ := raw E X
  let B := α.real Set.univ
  have hb : 0 < B := a.mass
  refine ⟨c,α,μ,(fun t x y => B⁻¹ * K t x y),K,a,hb,k.volume,
    (a.normalize k.volume).1,fun C hc o => ⟨a.ordinary k.volume hc (h C hc o),h C hc o⟩,?_,?_,?_⟩
  · intro t ht x y
    exact (mul_inv_cancel_left₀ hb.ne' _).symm
  · intro C β o w hc b hw
    obtain rfl := b.unique a
    have he := (u C μ o _ hc k.volume ((b.source k.volume hc).mp hw)).2
    refine ⟨rfl,fun t ht => funext fun y => ?_⟩
    exact (inv_mul_cancel_left₀ hb.ne' _).symm.trans (congrArg (B⁻¹ * ·) (congrFun (he t ht) y))
  intro t ht x y
  exact ⟨fun hy => mul_pos (inv_pos.mpr hb) ((p t ht x y).1 hy),
    fun hy => mul_eq_zero_of_right _ ((p t ht x y).2 hy)⟩

end Components
end
end PolarHeat.Riemann
