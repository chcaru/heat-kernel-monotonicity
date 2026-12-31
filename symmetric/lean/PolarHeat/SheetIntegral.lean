/-
Integrate over an evenly covered set by summing the branch integrals.
-/
import PolarHeat.SheetPush
import PolarHeat.ContinuousSheetTotal
import Mathlib.MeasureTheory.Integral.Bochner.Set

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

theorem integral [CompactSpace X] (c : IsCoveringMap p)
    (hs : s ⊆ b.U) (hm : MeasurableSet s)
    (hv : ∀ i, (β.restrict s).map (b.q i) = α.restrict (b.q i '' s))
    {g : X → ℝ} (hg : Integrable g α) :
    (∫ x in p ⁻¹' s, g x ∂α) = ∫ z in s, total c g z ∂β := by
  letI := count c y
  have hq : ∀ i, AEMeasurable (b.q i) (β.restrict s) :=
    fun i => ((b.regular i).mono hs).aemeasurable hm
  have hi : ∀ i, Integrable g ((β.restrict s).map (b.q i)) :=
    fun i => (hv i).symm ▸ hg.integrableOn (s:=b.q i '' s)
  have hr : (∫ z in s, total c g z ∂β) = ∫ z in s, ∑ i, g (b.q i z) ∂β :=
    setIntegral_congr_fun hm (fun _ hz => b.sum c g (hs hz))
  rw [hr,b.partition hs,integral_iUnion_fintype (fun i => b.measurable c.continuous i hs hm)
    (b.paired hs) (fun _ => hg.integrableOn),
    integral_finsetSum (f:=fun i z => g (b.q i z)) Finset.univ (fun i _ => (hi i).comp_aemeasurable (hq i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hv i]
  exact integral_map (hq i) (hi i).aestronglyMeasurable

end Branches

end Sheets
end
end PolarHeat.Riemann
