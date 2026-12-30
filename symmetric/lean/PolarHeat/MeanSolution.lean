/-
Averaging any classical solution over each fibre preserves the heat equation and the initial boundary.
-/
import PolarHeat.MeanLaplacian
import PolarHeat.MeanContinuity
import PolarHeat.ClassicalHeat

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

variable (F) in
theorem solution {U : ℝ → X → ℝ} (h : Solution E U) :
    Solution F (fun t => mean c (U t)) where
  continuous := continuous_flow c h.continuous
  twice t ht y := (mean_laplace c (h.twice t ht) y).1
  equation t ht y := by
    rw [(mean_laplace c (h.twice t ht) y).2]
    letI := count c y
    exact (HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i : p ⁻¹' {y} => fun s => U s i.val)
      (fun i _ => h.equation t ht i.val)).const_mul _

end Fibre
end
end PolarHeat.Riemann
