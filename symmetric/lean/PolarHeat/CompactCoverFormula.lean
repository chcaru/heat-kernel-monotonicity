/-
Covering formula for arbitrary compact Riemannian manifolds, with its sharp criterion for arithmetic averaging.
-/
import PolarHeat.CoverAverageCriterion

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

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace F Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

theorem covering :
    letI := Manifold.metrizableSpace 𝓘(ℝ,E) X
    letI := TopologicalSpace.metrizableSpaceMetric X
    letI := borel X
    letI := Manifold.metrizableSpace 𝓘(ℝ,F) Y
    letI := TopologicalSpace.metrizableSpaceMetric Y
    letI := borel Y
    (∃ α : Measure X, Volume.Raw E α) ∧ (∃ β : Measure Y, Volume.Raw F β) ∧
    ∀ {C : Connection E X} {D : Connection F Y} {μ : Measure X} {ν : Measure Y}
      {K : ℝ → X → X → ℝ} {L : ℝ → Y → Y → ℝ},
    IsLevi C → IsLevi D → ProbabilityVolume E μ → ProbabilityVolume F ν →
    (∀ o, PointHeat C μ o (fun t => K t o)) → (∀ o, PointHeat D ν o (fun t => L t o)) →
    ∀ {p : X → Y} (c : RiemannianCover F E p) {t : ℝ}, 0 < t →
    (∀ (α : Measure X) (β : Measure Y), Volume.Raw E α → Volume.Raw F β →
      ∀ (y : Y) (x : X), letI := Sheets.count c.2.1 y
        L t y (p x) = (β.real Set.univ / α.real Set.univ) * ∑ i : p ⁻¹' {y}, K t i.val x) ∧
    ((∀ (y : Y) (x : X), letI := Sheets.count c.2.1 y
        L t y (p x) = (Nat.card (p ⁻¹' {y}) : ℝ)⁻¹ * ∑ i : p ⁻¹' {y}, K t i.val x) ↔
      ∀ y z : Y, Nat.card (p ⁻¹' {y}) = Nat.card (p ⁻¹' {z})) ∧
    (PreconnectedSpace Y → ∀ (y : Y) (x : X), letI := Sheets.count c.2.1 y
      L t y (p x) = (Nat.card (p ⁻¹' {y}) : ℝ)⁻¹ * ∑ i : p ⁻¹' {y}, K t i.val x) := by
  letI := Manifold.metrizableSpace 𝓘(ℝ,E) X
  letI := TopologicalSpace.metrizableSpaceMetric X
  letI := borel X
  letI := Manifold.metrizableSpace 𝓘(ℝ,F) Y
  letI := TopologicalSpace.metrizableSpaceMetric Y
  letI := borel Y
  letI : BorelSpace X := ⟨rfl⟩
  letI : BorelSpace Y := ⟨rfl⟩
  refine ⟨raw E X,raw F Y,?_⟩
  intro C D μ ν K L hc hd hm hn hK hL p c t ht
  have k : FundamentalSolution E μ K := ⟨hm,fun o => hc.point_heat.mp (hK o)⟩
  have l : FundamentalSolution F ν L := ⟨hn,fun o => hd.point_heat.mp (hL o)⟩
  have ha := c.average_iff k l ht
  refine ⟨fun _ _ a b => c.kernel a b k l ht,ha,?_⟩
  intro i
  exact ha.mpr (Sheets.degree c.2.1 c.1).apply_eq_of_preconnectedSpace

end Components
end
end PolarHeat.Riemann
