/-
Reduce any flat vector to the parameter disk without changing its period class.
-/
import PolarHeat.OrbitPanel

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

variable {h}
namespace Panel
variable {Q : Submodule ℤ F} (d : Panel h Q)

theorem pos : 0 < d.r := by
  obtain ⟨z,-,hz⟩ := d.near 0
  exact (norm_nonneg _).trans_lt hz

theorem index : Nonempty d.I := by
  obtain ⟨i,-⟩ := d.tr.complete 0 (M.periods h).zero_mem
  exact ⟨i⟩

def reduce (x : F) : closedBall (0:F) d.r :=
  ⟨x - (d.near x).choose,by
    rw [mem_closedBall,dist_zero_right]
    exact (d.near x).choose_spec.2.le⟩

theorem small (x : F) : (d.reduce x).val - x ∈ Q := by
  change x - (d.near x).choose - x ∈ Q
  rw [sub_right_comm,sub_self,zero_sub]
  exact Q.neg_mem (d.near x).choose_spec.1

def pick (k : M.Rot) (x : F) : M.Disk F d.r := (k,d.reduce x)

theorem display_pick (k : M.Rot) (x : F) :
    q.display (d.pick k x) = q.pose k x := by
  apply q.inj
  change q.b (q.pose k (d.reduce x).val) = _
  rw [q.pose_image,q.pose_image,(M.period_diff h _ _).mp (d.tr.sub (d.small x))]

variable {a b : M.Disk F d.r}

def plus (a : M.Disk F d.r) (z : F) := d.pick a.1 (a.2.val + z)

theorem display_plus (a : M.Disk F d.r) {z : F} (hz : z ∈ M.periods h) :
    q.display (d.plus a z) = q.display a := by
  rw [plus,d.display_pick]
  apply q.inj
  rw [display,q.pose_image,q.pose_image,(M.period_diff h (a.2.val+z) a.2.val).mp
    (by rwa [add_sub_cancel_left])]
end Panel
end Orbit
end SymmetricPair
end
end PolarHeat
