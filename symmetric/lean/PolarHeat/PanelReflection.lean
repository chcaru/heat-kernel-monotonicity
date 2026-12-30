/-
A pointed continuous involution covering the point symmetry, reversing the lifted flat.
-/
import PolarHeat.OppositeFrames
import PolarHeat.OrbitDeck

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

def reflect : (d.model q).Space → (d.model q).Space :=
  Quotient.lift (fun a => (d.model q).lift (flipDisk a)) (by
    intro a b h'
    obtain ⟨U,e⟩ := (q.polarFrames h d.r).link_exists (a := a) (b := b)
      ((d.model q).respects h')
    apply (d.model q).lift_eq.mpr
    rw [show (d.model q).rel = (q.sheetsRule h d.lo d.r).relation from rfl,
      q.sheet_test h d.lo (q.flip_link h e),q.flip_jump h e]
    exact Q.neg_mem ((q.sheet_test h d.lo e).mp h'))

theorem reflect_cont : Continuous (d.reflect q) :=
  (d.model q).quotient.continuous_iff.mpr ((d.model q).quotient.continuous.comp flip_cont)

theorem reflect_twice : Function.Involutive (d.reflect q) := by
  intro y
  obtain ⟨a,rfl⟩ := (d.model q).onto y
  change (d.model q).lift (flipDisk (flipDisk a)) = _
  simp [flipDisk]

theorem reflect_axis (v : F) : d.reflect q (d.axis q v) = d.axis q (-v) := by
  symm
  let k : M.Rot := ⟨1,M.fullK.component.one⟩
  apply (d.up_eq_disk q k (-v) (flipDisk (d.pick k v)).2).mpr
  change -v - -(d.reduce v).val ∈ Q
  rw [neg_sub_neg]
  exact d.small v

theorem reflect_projects (y : (d.model q).Space) :
    (d.model q).map (d.reflect q y) = q.move M.S ((d.model q).map y) := by
  obtain ⟨a,rfl⟩ := (d.model q).onto y
  apply q.inj
  rw [q.action M.symmetry]
  exact q.flip_b a
end Panel
end Orbit
end SymmetricPair
end
end PolarHeat
