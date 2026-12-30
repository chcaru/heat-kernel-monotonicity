/-
Descend the central translation to a continuous map on the whole space.
-/
import PolarHeat.CoweightRelation
import PolarHeat.ClosedPose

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

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {v w : T} {y : F}

open Set Metric Harmonic Harmonic.Alcove
variable {z a b : F} [CompactSpace X]
    [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]
    [Fintype (M.Root F)] (p : CentralForm (M.roots h) (M.periods h))

/-- Central translation written in polar coordinates. -/
def centralMove (z : F) (x : X) : X :=
  q.pose (q.pose_surj h x).choose ((q.pose_surj h x).choose_spec.choose + z)

include p in
omit [CompactSpace X] in
theorem shift_pose (hz : z ∈ coweights (M.roots h)) (k : M.Rot) (a : F) :
    q.centralMove h z (q.pose k a) = q.pose k (a+z) := by
  suffices ∀ l : M.Rot, ∀ b : F, q.pose l b = q.pose k a →
      q.pose l (b+z) = q.pose k (a+z) from
    this _ _ (q.pose_surj h (q.pose k a)).choose_spec.choose_spec
  intro l b he
  have hh := congrArg q.b he
  rw [q.pose_image,q.pose_image] at hh
  have hu : star k.val * l.val ∈ M.fullK.component.carrier :=
    M.fullK.component.mul (M.fullK.component.inv k.2) l.2
  have he' : (star k.val * l.val) (M.point b) = M.point a := by
    rw [mul_apply_eq_comp,hh,← mul_apply_eq_comp,M.fullK.component.left k.2]
    rfl
  have hs := congrArg k.val (shifted_relation h p hz a b hu he')
  rw [← mul_apply_eq_comp,← mul_assoc,M.fullK.component.right k.2,one_mul] at hs
  apply q.inj
  rw [q.pose_image,q.pose_image,hs]

include p in
omit [CompactSpace X] in
theorem shift_chart (hz : z ∈ coweights (M.roots h)) (a : F) :
    q.centralMove h z (q.chart F a) = q.chart F (a+z) := by
  have he := q.shift_pose h p hz ⟨1,M.fullK.component.one⟩ a
  simpa only [pose,chart,q.move_one] using he

include p in
theorem shift_cont (hz : z ∈ coweights (M.roots h)) : Continuous (q.centralMove h z) := by
  let r := Metric.diam (univ : Set X)
  haveI := disk_compact M F r
  have hd : Continuous (fun v : M.Disk F r => q.display v) := q.display_cont
  apply (hd.isClosedMap.isQuotientMap hd (q.closed_pose h)).continuous_iff.mpr
  let g := fun v : M.Disk F r => (v.1,v.2.val+z)
  have hc : Continuous g := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).add continuous_const)
  exact (q.pose_cont.comp hc).congr fun _ => (q.shift_pose h p hz _ _).symm

end Orbit
end SymmetricPair
end
end PolarHeat
