/-
Pullback of a heat evolution on a compact Riemannian covering.
-/
import PolarHeat.CoverSolutionLift
import PolarHeat.HeatComparison

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Geometry Change Set
namespace RiemannianCover

variable {p : X → Y} (c : RiemannianCover F E p) {x : X} {y : Y} {z : E}

variable [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {K : ℝ → X → X → ℝ} {L : ℝ → Y → Y → ℝ}
    {t : ℝ}

include c

theorem intertwine [CompactSpace X] (k : HeatKernel E μ K) (l : HeatKernel F ν L)
    (ht : 0 < t) (x : X) {f : Y → ℝ} (hf : Continuous f) :
    (∫ z, K t x z * f (p z) ∂μ) = ∫ y, L t (p x) y * f y ∂ν := by
  have e := (k.solves (f ∘ p) (hf.comp c.2.1.continuous)).unique
    (c.pull_solution (l.solves f hf)) (fun a => by simp [action]) ht.le
  simpa only [action,if_neg ht.ne',Function.comp_apply] using congrFun e x

end RiemannianCover
end
end PolarHeat.Riemann
