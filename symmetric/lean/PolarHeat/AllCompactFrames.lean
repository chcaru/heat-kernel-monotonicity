/-
The full derivative estimate on any compact Riemannian manifold from the conventional volume and point source equation.
-/
import PolarHeat.PartFrameDecay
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

theorem all_frames (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    letI := Manifold.metrizableSpace 𝓘(ℝ,E) X
    letI := TopologicalSpace.metrizableSpaceMetric X
    letI := borel X
    ∀ {C : Connection E X} {μ : Measure X} {K : ℝ → X → X → ℝ},
    IsLevi C → ProbabilityVolume E μ →
    (∀ o, PointHeat C μ o (fun t => K t o)) →
    ∃ T : ℝ, 0 < T ∧ ∀ t, 0 < t → t < T → ∀ x y : X, ∀ {ι : Type} [Fintype ι]
      (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,E) y)),
      Real.sqrt (∑ v : Fin n → ι, Levi.tensor (K t x) y (a ∘ v)^2) ≤
        if riemannianEDist 𝓘(ℝ,E) x y = ⊤ then 0
        else Real.exp ((δ - (riemannianEDist 𝓘(ℝ,E) x y).toReal^2)/(4*t)) := by
  letI := Manifold.metrizableSpace 𝓘(ℝ,E) X
  letI := TopologicalSpace.metrizableSpaceMetric X
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  intro C μ K h v u
  have D : FundamentalSolution E μ K := ⟨v,fun o => h.point_heat.mp (u o)⟩
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y, frameEstimate E K n δ t y := by
    apply common_time
    intro x
    obtain ⟨Y,m,c,a,g,b,r,l,z,M,B,p,y,L,d,e,_,k⟩ := part_at v x
    exact ⟨Set.range p,d.embedding.isOpen_range,⟨y,e⟩,d.frame_decay D k n hδ⟩
  obtain ⟨T,hT,hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  exact ⟨T,hT,fun _ ht hl x y => hq ⟨ht,hl⟩ y x⟩

end Components
end
end PolarHeat.Riemann
