/-
A smooth ambient logarithm inverts the small tangent ball on a factor.
-/
import PolarHeat.LeafMotion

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

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable {D : Submodule ℝ T} {v w : T}

open Submodule

namespace Leaf
variable {q} [FiniteDimensional ℝ T] (l : q.Leaf D)

def recover (y : H) : D := D.orthogonalProjectionOnto (l.d.L y)

theorem local_recover (u : D) (hu : ‖u‖ < l.d.r) :
    l.recover (M.point u) = u ∧ ContDiffAt ℝ ∞ l.recover (M.point u) := by
  obtain ⟨-,he,hc⟩ := l.d.near u hu
  refine ⟨?_,D.orthogonalProjectionOnto.contDiff.contDiffAt.comp _ hc⟩
  rw [recover,he,orthogonalProjectionOnto_mem_subspace_eq_self]

theorem near_pole (y : q.piece D) (hy : dist y (q.base D) < l.d.r) :
    ∃ v : D, ‖v‖ < l.d.r ∧ q.param D v = y := by
  obtain ⟨v,hv,he,hn⟩ := l.shortest y
  refine ⟨⟨v,hv⟩,?_,Subtype.ext he⟩
  change ‖v‖ < l.d.r
  rw [hn,dist_comm]
  exact hy

theorem smooth_recovery (y : q.piece D) (hy : dist y (q.base D) < l.d.r) :
    ContDiffAt ℝ ∞ l.recover (q.b y) := by
  obtain ⟨v,hv,rfl⟩ := l.near_pole y hy
  change ContDiffAt ℝ ∞ l.recover (q.b (q.exp v))
  rw [q.image]
  exact (l.local_recover v hv).2

omit [FiniteDimensional ℝ T] in
theorem small_param (v : D) (hv : ‖v‖ < l.d.r) :
    dist (q.param D v) (q.base D) = ‖v‖ :=
  (dist_comm ..).trans (l.d.near v hv).1

variable [CompactSpace X]

def origin : OpenPartialHomeomorph (q.piece D) D where
  toFun y := l.recover (q.b y)
  invFun := q.param D
  source := Metric.ball (q.base D) l.d.r
  target := Metric.ball 0 l.d.r
  map_source' := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := l.near_pole y hy
    change l.recover (q.b (q.exp v)) ∈ Metric.ball 0 l.d.r
    rwa [q.image,(l.local_recover v hv).1,Metric.mem_ball,dist_zero_right]
  map_target' := by
    intro v hv
    rw [Metric.mem_ball,dist_zero_right] at hv
    rwa [Metric.mem_ball,l.small_param v hv]
  left_inv' := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := l.near_pole y hy
    change q.param D (l.recover (q.b (q.exp v))) = q.param D v
    rw [q.image,(l.local_recover v hv).1]
  right_inv' := by
    intro v hv
    rw [Metric.mem_ball,dist_zero_right] at hv
    change l.recover (q.b (q.exp v)) = v
    rw [q.image,(l.local_recover v hv).1]
  continuousOn_toFun := fun y hy => (((l.smooth_recovery y hy).continuousAt.comp q.continuous.continuousAt).comp
    continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun := (q.param_cont D).continuousOn
  open_source := Metric.isOpen_ball
  open_target := Metric.isOpen_ball

end Leaf
end Orbit
end SymmetricPair
end
end PolarHeat
