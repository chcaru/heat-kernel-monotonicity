/-
Intertwine the two classical heat actions by uniqueness on the base manifold.
-/
import PolarHeat.MeanSolution
import PolarHeat.HeatUniqueness
import PolarHeat.HeatPairing

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {x : X} {a : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Metric
namespace Fibre

variable {y : Y} {b : F} {p : X → Y} {q : Y → X}

variable [CompactSpace X] (c : LocalCover p)

variable [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    {K : ℝ → X → X → ℝ} {L : ℝ → Y → Y → ℝ}
    (k : HeatKernel E μ K) (l : HeatKernel F ν L)
    {t : ℝ}
include k l

omit [BorelSpace X] [BorelSpace Y] in
theorem intertwine {g : X → ℝ} (hg : Continuous g) (ht : 0 ≤ t) :
    mean c (action μ K g t) = action ν L (mean c g) t := by
  refine (solution F c (k.solves g hg)).unique (l.solves _ (continuous_mean c hg)) ?_ ht
  intro y
  simp [action,mean]

omit [BorelSpace X] in
theorem integral_step {g : X → ℝ} (hg : Continuous g) (ht : 0 < t) :
    (∫ y, mean c (action μ K g t) y ∂ν) = ∫ y, mean c g y ∂ν := by
  rw [intertwine c k l hg ht.le]
  simpa only [mul_one,action,if_true,ht.ne',if_false] using
    (l.solves _ (continuous_mean c hg)).balance (constant 1) l.volume ht

end Fibre
end
end PolarHeat.Riemann
