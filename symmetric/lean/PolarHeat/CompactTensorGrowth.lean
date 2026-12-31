/-
A global polynomial bound valid at all poles, all points and in all orthonormal frames.
-/
import PolarHeat.ChartTensorGrowth
import PolarHeat.CompactPowerBound
import PolarHeat.HeatTensorBound

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

namespace HeatKernel
open Real Stencil
include k

open Geometry.Tensor

open Levi

theorem tensor_growth (n : ℕ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ y x : X, ∀ {ι : Type} [Fintype ι]
      (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,E) x)),
      Real.sqrt (∑ v : Fin n → ι, tensor (K t y) x (a ∘ v)^2) ≤ C / t^m := by
  obtain ⟨m,C,hC,h⟩ := compact_powers
    (P:=fun t x A => ∀ y, covariantNorm E (K t y) n x ≤ A)
    (fun _ _ _ _ hab ha y => (ha y).trans hab) (fun p => k.growth_near p n)
  refine ⟨m,C,hC,?_⟩
  intro t ht y x ι _ a
  have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (K t y) :=
    (k.smooth_endpoints t ht.1).comp (contMDiff_const.prodMk contMDiff_id)
  rw [← tensor_norm hs x n]
  exact h t ht x y

end HeatKernel
end
end PolarHeat.Riemann
