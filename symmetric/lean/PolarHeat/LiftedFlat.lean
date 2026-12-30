/-
Each rotated flat lifts with precisely the prescribed periods.
-/
import PolarHeat.OrbitCover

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

def up (k : M.Rot) (x : F) := (d.model q).lift (d.pick k x)

theorem project (k : M.Rot) (x : F) :
    (d.model q).map (d.up q k x) = q.pose k x := d.display_pick q k x

theorem up_eq_disk (k : M.Rot) (x : F) (a : closedBall (0:F) d.r) :
    d.up q k x = (d.model q).lift (k,a) ↔ x-a.val ∈ Q := by
  let v := d.pick k x
  have hi := d.small x
  change (d.model q).lift v = _ ↔ _
  constructor
  · intro he
    have hp : (d.reduce x).val - a.val ∈ M.periods h := by
      have hg : q.pose k (d.reduce x).val = q.pose k a.val :=
        congrArg (d.model q).map he
      rw [pose,pose,(q.move k.val).injective.eq_iff] at hg
      rw [M.period_diff,← q.image,← q.image,hg]
    have hq := (q.parallel h d.lo (a := (k,a)) (b := v) rfl hp).mp
      ((d.model q).lift_eq.mp he.symm)
    change (d.reduce x).val - a.val ∈ Q at hq
    simpa using Q.sub_mem hq hi
  intro hx
  have hq : (d.reduce x).val - a.val ∈ Q := by simpa using Q.add_mem hi hx
  exact ((d.model q).lift_eq.mpr
    ((q.parallel h d.lo (a := (k,a)) (b := v) rfl (d.tr.sub hq)).mpr hq)).symm

theorem up_eq (k : M.Rot) (x y : F) :
    d.up q k x = d.up q k y ↔ x-y ∈ Q := by
  rw [show d.up q k y = (d.model q).lift (k,d.reduce y) from rfl,d.up_eq_disk]
  constructor
  · intro he
    simpa using Q.add_mem he (d.small y)
  intro he
  simpa using Q.sub_mem he (d.small y)

theorem up_lift (a : M.Disk F d.r) :
    d.up q a.1 a.2.val = (d.model q).lift a :=
  (d.up_eq_disk q _ _ _).mpr (by rw [sub_self];exact Q.zero_mem)
end Panel
end Orbit
end SymmetricPair
end
end PolarHeat
