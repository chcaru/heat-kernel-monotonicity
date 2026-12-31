/-
Sheet sums are continuous. The number of sheets is constant on any preconnected base.
-/
import PolarHeat.SheetPartition

open Filter Metric Bundle Set
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

namespace Sheets

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : X → Y} {y : Y}
    [CompactSpace X] (c : IsCoveringMap p)

theorem Branches.sum (b : Branches p y) (g : X → ℝ) {z : Y} (hz : z ∈ b.U) :
    letI := count c y
    total c g z = ∑ i, g (b.q i z) := by
  letI := count c y
  obtain ⟨e,h⟩ := b.enumerate z hz
  rw [total_eq c g e]
  exact Finset.sum_congr rfl fun i _ => congrArg g (h i)

theorem continuous (h : Function.Surjective p) {g : X → ℝ} (hg : Continuous g) :
    Continuous (total c g) := by
  rw [continuous_iff_continuousAt]
  intro y
  letI := count c y
  let b := branches c h y
  have he : ContinuousOn (fun z => ∑ i, g (b.q i z)) b.U :=
    continuousOn_finsetSum _ (fun i _ => hg.comp_continuousOn (b.regular i))
  exact (he.congr (fun z hz => b.sum c g hz)).continuousAt (b.base.mem_nhds b.mem)

omit [CompactSpace X] in
include c in
theorem degree (h : Function.Surjective p) :
    IsLocallyConstant (fun y => Nat.card (p ⁻¹' {y})) := by
  intro s
  rw [isOpen_iff_mem_nhds]
  intro y hy
  let b := branches c h y
  filter_upwards [b.base.mem_nhds b.mem] with z hz
  obtain ⟨e,_⟩ := b.enumerate z hz
  change Nat.card (p ⁻¹' {z}) ∈ s
  rwa [← Nat.card_congr e]

end Sheets
end
end PolarHeat.Riemann
