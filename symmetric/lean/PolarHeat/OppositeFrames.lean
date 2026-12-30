/-
Negating all logarithms preserves comparisons and negates the comparison period.
-/
import PolarHeat.ReflectionStabilizer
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

def flipDisk (a : M.Disk F r) : M.Disk F r :=
  (a.1,⟨-a.2.val,by
    rw [mem_closedBall,dist_zero_right,norm_neg,← dist_zero_right,← mem_closedBall]
    exact a.2.2⟩)

omit [CompactSpace X] [FiniteDimensional ℝ T] in
theorem flip_cont : Continuous (flipDisk (M := M) (F := F) (r := r)) :=
  continuous_fst.prodMk (continuous_snd.subtype_val.neg.subtype_mk _)

omit [CompactSpace X] [FiniteDimensional ℝ T] in
theorem flip_b (a : M.Disk F r) :
    q.b (q.display (flipDisk a)) = M.S (q.b (q.display a)) := by
  have hk := M.fullK.component.subset a.1.2
  rw [display,display,q.pose_image,q.pose_image]
  change a.1.val (M.point (-(a.2.val:T))) = _
  rw [M.central_symmetry,← mul_apply_eq_comp,(M.natural hk.1 hk.2).eq]
  rfl

theorem flip_link (e : (q.polarFrames h r).Link a b U) :
    (q.polarFrames h r).Link (flipDisk a) (flipDisk b) U := by
  obtain ⟨W,hw,he⟩ := e.by_stab
  refine ⟨q.inj ?_,e.normal,W,?_,he⟩
  · change q.b (q.display _) = q.b (q.display _)
    rw [q.flip_b,q.flip_b,show q.display a = q.display b from e.same]
  change W ∈ (M.fullK.component.atPoint (q.b (q.display _))).carrier
  rw [q.flip_b]
  exact M.flipped_stab _ _ hw

theorem flip_jump (e : (q.polarFrames h r).Link a b U) :
    q.jump h (q.flip_link h e) = -q.jump h e := by
  let k := M.fullK.component.onFlat (F := F) (U := U) e.normal
  change k (-b.2.val) - (-a.2.val) = -(k b.2.val - a.2.val)
  rw [map_neg]
  abel
end Orbit
end SymmetricPair
end
end PolarHeat
