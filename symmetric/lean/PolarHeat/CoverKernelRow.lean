/-
Test the two evolutions against all continuous data and recover the formula pointwise.
-/
import PolarHeat.CoverHeatAction
import PolarHeat.CoverNormalizedIntegral
import PolarHeat.HeatUniqueness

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

open Sheets
open Volume

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {α μ : Measure X} {β ν : Measure Y}

variable [CompactSpace X] [CompactSpace Y]

variable {K : ℝ → X → X → ℝ} {L : ℝ → Y → Y → ℝ} {t : ℝ}

include c

theorem row (a : Raw E α) (d : Raw F β)
    (k : HeatKernel E μ K) (l : HeatKernel F ν L) (ht : 0 < t) (x : X) :
    L t (p x) = fun y => (β.real univ / α.real univ) * Sheets.total c.2.1 (K t x) y := by
  have hg := k.row ht x
  refine l.test_ext (l.row ht (p x))
    (continuous_const.mul (Sheets.continuous c.2.1 c.1 hg)) ?_
  intro f hf
  rw [← c.intertwine k l ht x hf,
    c.probability_integral (g:=fun z => K t x z * f (p z)) a d k.volume l.volume (hg.mul (hf.comp c.2.1.continuous))]
  simp only [Sheets.total_mul,mul_assoc,integral_const_mul]

end RiemannianCover
end
end PolarHeat.Riemann
