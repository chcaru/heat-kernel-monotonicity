/-
At any one positive time the unweighted arithmetic mean works for every pole exactly for constant degree.
-/
import PolarHeat.CoverSources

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

theorem average_iff (k : FundamentalSolution E μ K) (l : FundamentalSolution F ν L)
    (ht : 0 < t) :
    (∀ (y : Y) (x : X), letI := Sheets.count c.2.1 y
      L t y (p x) = (Nat.card (p ⁻¹' {y}) : ℝ)⁻¹ * ∑ i : p ⁻¹' {y}, K t i.val x) ↔
    ∀ y z : Y, Nat.card (p ⁻¹' {y}) = Nat.card (p ⁻¹' {z}) := by
  obtain ⟨α,a⟩ := Components.raw E X
  obtain ⟨β,d⟩ := Components.raw F Y
  constructor
  · intro h
    have he (y : Y) : β.real univ / α.real univ = (Nat.card (p ⁻¹' {y}) : ℝ)⁻¹ := by
      letI := Sheets.count c.2.1 y
      obtain ⟨z,hz⟩ := exists_ne_zero_of_integral_ne_zero
        (((Components.classical l).unit ht y).trans_ne one_ne_zero)
      obtain ⟨x,rfl⟩ := c.1 z
      have e := c.kernel a d k l ht y x
      rw [e] at hz
      exact mul_right_cancel₀ (right_ne_zero_of_mul hz) (e.symm.trans (h y x))
    exact fun y z => Nat.cast_injective (inv_injective ((he y).symm.trans (he z)))
  · intro h y x
    letI : Nonempty Y := ⟨y⟩
    letI := Sheets.count c.2.1 y
    rw [c.kernel a d k l ht y x,c.ratio a d (fun z => h z y)]

end RiemannianCover
end
end PolarHeat.Riemann
