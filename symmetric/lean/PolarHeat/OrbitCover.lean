/-
Connected finite covering of the matrix orbit with sheets labelled by the period quotient.
-/
import PolarHeat.CosetLabels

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

theorem plus_onto (he : q.display u = q.display v) :
    ∃ i : d.I, (q.sheetsRule h d.lo d.r).relation (d.plus u (d.W i)) v := by
  obtain ⟨U,e⟩ := (q.polarFrames h d.r).link_exists (a := u) (b := v) he
  obtain ⟨i,hi⟩ := d.tr.complete _ (q.jump_period h e)
  exact ⟨i,(d.plus_mem q e (d.tr.periods i)).mpr hi⟩

def model : Model (M.Disk F d.r) X d.I :=
  (q.sheetsRule h d.lo d.r).model d.I (by
    intro x
    obtain ⟨k,v,hx⟩ := q.pose_surj h x
    let a := d.pick k v
    have ha : q.display a = x := (d.display_pick q k v).trans hx
    exact ⟨fun i => d.plus a (d.W i),fun i => (d.display_plus q a (d.tr.periods i)).trans ha,
      d.plus_unique q a,fun b hb => d.plus_onto q (ha.trans hb.symm)⟩)

theorem covering : IsCoveringMap (d.model q).map := by
  haveI := disk_compact M F d.r
  haveI := d.fin
  haveI := d.index
  exact (d.model q).cover

theorem compact : CompactSpace (d.model q).Space := by
  haveI := disk_compact M F d.r
  exact inferInstanceAs (CompactSpace (Quotient _))

theorem connected : ConnectedSpace (d.model q).Space := by
  haveI := disk_connected M F d.pos.le
  exact inferInstanceAs (ConnectedSpace (Quotient _))

theorem hausdorff : T2Space (d.model q).Space := by
  haveI := disk_compact M F d.r
  exact (d.model q).t2
end Panel
end Orbit
end SymmetricPair
end
end PolarHeat
