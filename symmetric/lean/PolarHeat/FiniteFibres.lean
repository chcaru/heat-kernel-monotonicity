/-
A compact Riemannian cover has nonempty finite fibres. Use counting probability on each one.
-/
import PolarHeat.SymmetricManifold

open Filter Metric Bundle
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

namespace Fibre
variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : X → Y} {y : Y}
    [CompactSpace X] (c : LocalCover p)

include c in
theorem finite (y : Y) : Finite (p ⁻¹' {y}) := by
  haveI := (c.2.1 y).discreteTopology_fiber
  haveI : CompactSpace (p ⁻¹' {y}) :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage c.2.1.continuous).isCompact
  exact finite_of_compact_of_discrete

omit [CompactSpace X] in
include c in
theorem inhabited (y : Y) : Nonempty (p ⁻¹' {y}) :=
  let ⟨x,hx⟩ := c.1 y
  ⟨⟨x,hx⟩⟩

abbrev count (c : LocalCover p) (y : Y) : Fintype (p ⁻¹' {y}) :=
  @Fintype.ofFinite _ (finite c y)

def mean (c : LocalCover p) (g : X → ℝ) (y : Y) : ℝ :=
  letI := count c y
  (Fintype.card (p ⁻¹' {y}) : ℝ)⁻¹ * ∑ i : p ⁻¹' {y}, g i

theorem mean_eq {ι : Type} [Fintype ι] (g : X → ℝ) (e : ι ≃ (p ⁻¹' {y})) :
    mean c g y = (Fintype.card ι : ℝ)⁻¹ * ∑ i, g (e i) := by
  letI := count c y
  unfold mean
  rw [Fintype.card_congr e,e.sum_comp (fun i => g i)]

end Fibre
end
end PolarHeat.Riemann
