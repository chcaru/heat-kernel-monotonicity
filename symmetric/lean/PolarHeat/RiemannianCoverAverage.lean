/-
Finite Riemannian covers and the probability-normalized kernel. The pole may lie on any fibre.
-/
import PolarHeat.FibreIntegral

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

variable {g : X → ℝ} {B C : ℝ}

theorem average (ht : 0 < t) (y : Y) (x : X) :
    mean c (fun u => K t u x) y = L t y (p x) := by
  refine congrFun (k.test_ext (row_continuous c k ht y)
    ((l.row ht y).comp c.2.1.continuous) ?_) x
  intro g hg
  rw [integral c k ht hg,intertwine c k l hg ht.le]
  have he := disintegrate c k l (g := fun z => L t y (p z)*g z) (((l.row ht y).comp c.2.1.continuous).mul hg)
  simp only [multiply] at he
  simpa only [action,if_neg ht.ne',Function.comp_apply] using he

end Fibre
end
end PolarHeat.Riemann
