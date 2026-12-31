/-
Over a sufficiently small open base each sheet is a volume-preserving copy, including on all Borel subsets.
-/
import PolarHeat.SmallCoverSheets
import PolarHeat.SheetIntegral

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Geometry Change Set
namespace RiemannianCover

variable {p : X → Y} (c : RiemannianCover F E p) {x : X} {y : Y} {z : E}

open Sheets
open Volume

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {α : Measure X} {β : Measure Y}

variable [CompactSpace X]

include c

theorem local_volume (a : Raw E α) (d : Raw F β) (y : Y) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∀ s, MeasurableSet s → s ⊆ U →
      ∀ g : X → ℝ, Integrable g α →
        (∫ x in p ⁻¹' s, g x ∂α) = ∫ z in s, Sheets.total c.2.1 g z ∂β := by
  let b := branches c.2.1 c.1 y
  obtain ⟨U,ho,hy,hb,hY,hX⟩ := c.small b
  refine ⟨U,ho,hy,?_⟩
  intro s hm hs g hg
  have h := hs.trans hb
  refine b.integral c.2.1 h hm (fun i => b.push i h hm ?_) hg
  intro t ht ht'
  have h' := ht.trans h
  obtain ⟨hinj,he⟩ := b.projects_on i h'
  have hz := b.measurable c.2.1.continuous i h' ht'
  have h₁ : MeasurableSet (p '' (b.q i '' t)) := he.symm ▸ ht'
  have h₂ : p '' (b.q i '' t) ⊆ (chartAt F y).source := he.symm ▸ ht.trans (hs.trans hY)
  rw [c.on_sheet a d hz h₁ hinj ((image_mono (ht.trans hs)).trans (hX i)) h₂,he]

end RiemannianCover
end
end PolarHeat.Riemann
