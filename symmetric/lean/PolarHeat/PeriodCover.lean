/-
Realize every finite-index enlargement of the coroot group inside the period lattice.
-/
import PolarHeat.FlatLift
import PolarHeat.FiniteSheets

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {F : Submodule ℝ T} (h : M.Flat F)

open Set PolarQuotient Metric
variable [FiniteDimensional ℝ T] {r : ℝ} {a b c : M.Disk F r}

variable [CompactSpace X]

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]

variable {Q : Submodule ℤ F} (lo : corootSpan (M.roots h) ≤ Q)

include q in
theorem realizes {ι : Type} [Finite ι] {W : ι → F}
    (lo : corootSpan (M.roots h) ≤ Q) (tr : Transversal (M.periods h) Q W) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (_ : T2Space Y) (p : Y → X),
      Nonempty (FlatLift p (fun v : F => q.exp v) (q.move M.S) Q) := by
  obtain ⟨d⟩ := q.panel_exists h lo tr
  exact ⟨(d.model q).Space,inferInstance,d.compact q,d.connected q,d.hausdorff q,
    (d.model q).map,⟨d.flatLift q⟩⟩

include q in
theorem compact_lift [Fintype (M.Root F)] (hc : CentralForm (M.roots h) (M.periods h)) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (_ : T2Space Y) (p : Y → X),
      Nonempty (FlatLift p (fun v : F => q.exp v) (q.move M.S)
        (Deck.compactPeriods (M.roots h) (M.periods h))) := by
  obtain ⟨ι,_,W,tr,-⟩ := Deck.sheets hc
  exact q.realizes h le_sup_left tr
end Orbit
end SymmetricPair
end
end PolarHeat
