/-
Lift the point-source kernel through a finite Riemannian cover, without a connectedness hypothesis.
-/
import PolarHeat.CoverKernelRow
import PolarHeat.SheetDegreeVolume
import PolarHeat.CompactHeatExistence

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

theorem kernel (a : Raw E α) (d : Raw F β)
    (k : FundamentalSolution E μ K) (l : FundamentalSolution F ν L)
    (ht : 0 < t) (y : Y) (x : X) :
    letI := Sheets.count c.2.1 y
    L t y (p x) = (β.real univ / α.real univ) * ∑ i : p ⁻¹' {y}, K t i.val x := by
  letI := Sheets.count c.2.1 y
  have h := congrFun (c.row a d (Components.classical k) (Components.classical l) ht x) y
  rw [Components.balance l ht y (p x),h]
  exact congrArg _ (Finset.sum_congr rfl (fun i _ => Components.balance k ht x i.val))

end RiemannianCover
end
end PolarHeat.Riemann
