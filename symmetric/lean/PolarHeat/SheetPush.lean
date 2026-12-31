/-
A sheet with the correct volume on all its Borel subsets is the pushforward by the local inverse.
-/
import PolarHeat.MeasurableSheet
import Mathlib.MeasureTheory.Measure.Map

open Filter Metric Bundle Set
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

namespace Sheets

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : X → Y} {y : Y}

namespace Branches

variable (b : Branches p y) {s : Set Y} {z : Y} {i j : (p ⁻¹' {y})}

open MeasureTheory

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {α : Measure X} {β : Measure Y}

theorem push (i : p ⁻¹' {y}) (hs : s ⊆ b.U) (hm : MeasurableSet s)
    (hv : ∀ t ⊆ s, MeasurableSet t → α (b.q i '' t) = β t) :
    (β.restrict s).map (b.q i) = α.restrict (b.q i '' s) := by
  apply Measure.ext
  intro A ha
  have hq := ((b.regular i).mono hs).aemeasurable (μ:=β) hm
  rw [Measure.map_apply_of_aemeasurable hq ha,Measure.restrict_apply' hm,
      Measure.restrict_apply ha,← hv _ inter_subset_right (b.inverse i hs hm ha)]
  congr 1
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨hz.1,z,hz.2,rfl⟩
  · rintro ⟨ha',z,hz,rfl⟩
    exact ⟨z,⟨ha',hz⟩,rfl⟩

end Branches

end Sheets
end
end PolarHeat.Riemann
