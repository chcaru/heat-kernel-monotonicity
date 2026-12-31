/-
Global polynomial growth for probability-normalized kernels on manifolds with arbitrary components.
-/
import PolarHeat.AllCompactFrames
import PolarHeat.CompactTensorGrowth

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

theorem polynomial (n : ℕ) :
    letI := Manifold.metrizableSpace 𝓘(ℝ,E) X
    letI := TopologicalSpace.metrizableSpaceMetric X
    letI := borel X
    ∀ {C : Connection E X} {μ : Measure X} {K : ℝ → X → X → ℝ},
    IsLevi C → ProbabilityVolume E μ →
    (∀ o, PointHeat C μ o (fun t => K t o)) →
    ∃ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ y x : X, ∀ {ι : Type} [Fintype ι]
      (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,E) y)),
      Real.sqrt (∑ v : Fin n → ι, Levi.tensor (K t x) y (a ∘ v)^2) ≤ B / t^m := by
  letI := Manifold.metrizableSpace 𝓘(ℝ,E) X
  letI := TopologicalSpace.metrizableSpaceMetric X
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  intro C μ K h v u
  have D : FundamentalSolution E μ K := ⟨v,fun o => h.point_heat.mp (u o)⟩
  refine Stencil.compact_powers (P:=fun t y A => ∀ x : X, ∀ {ι : Type} [Fintype ι]
      (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,E) y)),
      Real.sqrt (∑ v : Fin n → ι, Levi.tensor (K t x) y (a ∘ v)^2) ≤ A)
      (fun _ _ _ _ hab ha y _ _ a => (ha y a).trans hab) ?_
  intro x
  obtain ⟨Y,b,c,g,i,q,r,l,z,M,H,p,y,L,d,e,_,k⟩ := part_at v x
  letI : Nonempty Y := ⟨y⟩
  have hc := inv_pos.mpr (d.mass_pos v)
  obtain ⟨m,B,hB,hk⟩ := k.tensor_growth n
  refine ⟨Set.range p,d.embedding.isOpen_range.mem_nhds ⟨y,e⟩,m,
    (mass μ p)⁻¹ * B,mul_pos hc hB,?_⟩
  intro t ht w hw a ι _ f
  obtain ⟨j,rfl⟩ := hw
  by_cases ha : a ∈ Set.range p
  · obtain ⟨u,rfl⟩ := ha
    rw [d.scalar_bound j hc (d.inside D k ht.1 u),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hk t ht u j _) hc.le
  · simp only [d.off_tensor j (d.outside D k ht.1 ha),sq,zero_mul,Finset.sum_const_zero,Real.sqrt_zero]
    exact div_nonneg (mul_pos hc hB).le (pow_pos ht.1 _).le

end Components
end
end PolarHeat.Riemann
