/-
Translation of a representative subtracts the same period from its comparison label.
-/
import PolarHeat.PanelReduction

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

variable {h}
namespace Panel
variable {Q : Submodule ℤ F} (d : Panel h Q)

variable {u v w : M.Disk F d.r}

omit [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)] in
theorem plus_link (e : (q.polarFrames h d.r).Link u v U)
    {z : F} (hz : z ∈ M.periods h) :
    (q.polarFrames h d.r).Link (d.plus u z) v U := by
  obtain ⟨W,hw,he⟩ := e.by_stab
  refine ⟨(d.display_plus q u hz).trans e.same,e.normal,W,?_,he⟩
  change W ∈ (M.fullK.component.atPoint (q.b (q.display (d.plus u z)))).carrier
  rw [d.display_plus q u hz]
  exact hw

theorem plus_mem (e : (q.polarFrames h d.r).Link u v U)
    {z : F} (hz : z ∈ M.periods h) :
    (q.sheetsRule h d.lo d.r).relation (d.plus u z) v ↔ q.jump h e - z ∈ Q := by
  rw [q.sheet_test h d.lo (d.plus_link q e hz)]
  have he : q.jump h (d.plus_link q e hz) =
      q.jump h e - z - ((d.reduce (u.2.val + z)).val - (u.2.val + z)) := by
    let k := M.fullK.component.onFlat (F := F) (U := U) e.normal
    change k v.2.val - (d.reduce (u.2.val + z)).val = k v.2.val - u.2.val - z - _
    abel
  rw [he]
  exact Q.sub_mem_iff_left (d.small _)

theorem plus_unique (u : M.Disk F d.r) (i j : d.I)
    (he : (q.sheetsRule h d.lo d.r).relation (d.plus u (d.W i)) (d.plus u (d.W j))) :
    i = j := by
  have h₁ := d.small (u.2.val + d.W i)
  have h₂ := d.small (u.2.val + d.W j)
  have hp : (d.plus u (d.W j)).2.val - (d.plus u (d.W i)).2.val ∈ M.periods h := by
    let p := M.periods h
    convert p.add_mem (d.tr.sub (Q.sub_mem h₂ h₁)) (p.sub_mem (d.tr.periods j) (d.tr.periods i)) using 1
    change (d.reduce _).val - (d.reduce _).val = _
    abel
  have hi := (q.parallel h d.lo (a := d.plus u (d.W i)) (b := d.plus u (d.W j)) rfl hp).mp he
  apply d.tr.unique
  convert Q.sub_mem (Q.sub_mem h₂ h₁) hi using 1
  change _ = _ - ((d.reduce _).val - (d.reduce _).val)
  abel
end Panel
end Orbit
end SymmetricPair
end
end PolarHeat
