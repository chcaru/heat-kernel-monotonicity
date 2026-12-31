/-
Count the sheets of a compact covering and sum a function over each fibre.
-/
import PolarHeat.FiniteFibres

open Filter Metric Bundle Set
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

namespace Sheets

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : X → Y} {y : Y}
    [CompactSpace X] (c : IsCoveringMap p)

include c in
theorem finite (y : Y) : Finite (p ⁻¹' {y}) := by
  haveI := (c y).discreteTopology_fiber
  haveI : CompactSpace (p ⁻¹' {y}) :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage c.continuous).isCompact
  exact finite_of_compact_of_discrete

abbrev count (c : IsCoveringMap p) (y : Y) : Fintype (p ⁻¹' {y}) :=
  @Fintype.ofFinite _ (finite c y)

def total (c : IsCoveringMap p) (g : X → ℝ) (y : Y) : ℝ :=
  letI := count c y
  ∑ i : p ⁻¹' {y}, g i

theorem total_eq {ι : Type} [Fintype ι] (g : X → ℝ) (e : ι ≃ (p ⁻¹' {y})) :
    total c g y = ∑ i, g (e i) := by
  letI := count c y
  exact (e.sum_comp (fun i => g i)).symm

theorem total_mul (g : X → ℝ) (f : Y → ℝ) (y : Y) :
    total c (fun z => g z * f (p z)) y = total c g y * f y := by
  letI := count c y
  unfold total
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [show p i = y from i.property]

theorem total_one (y : Y) : total c (fun _ => 1) y = (Nat.card (p ⁻¹' {y}) : ℝ) := by
  letI := count c y
  simp [total,Nat.card_eq_fintype_card]

end Sheets
end
end PolarHeat.Riemann
