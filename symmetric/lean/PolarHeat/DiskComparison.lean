/-
Compact connected rotation parameters admit normalizing comparisons at every endpoint.
-/
import PolarHeat.OrbitParameters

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

theorem disk_compact (M : SymmetricPair T H) (F : Submodule ℝ T) (r : ℝ) :
    CompactSpace (M.Disk F r) := by
  haveI := isCompact_iff_compactSpace.mp M.fullK.component.compact
  haveI := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:F) r)
  exact inferInstanceAs (CompactSpace (M.fullK.component.carrier × closedBall (0:F) r))

omit [FiniteDimensional ℝ T] in
theorem disk_connected (M : SymmetricPair T H) (F : Submodule ℝ T) (hr : 0 ≤ r) :
    ConnectedSpace (M.Disk F r) := by
  haveI := isConnected_iff_connectedSpace.mp
    (show IsConnected M.fullK.component.carrier from ⟨⟨1,M.fullK.component.one⟩,M.fullK.conn⟩)
  haveI := isConnected_iff_connectedSpace.mp ((convex_closedBall (0:F) r).isConnected
    ⟨0,mem_closedBall_self hr⟩)
  exact inferInstanceAs (ConnectedSpace (M.fullK.component.carrier × closedBall (0:F) r))

omit [FiniteDimensional ℝ T] in
theorem unrotate (a : M.Disk F r) :
    star a.1.val (q.b (q.display a)) = M.point a.2.val := by
  rw [display,q.pose_image,← mul_apply_eq_comp,M.fullK.component.left a.1.2]
  rfl

include h in
theorem compare_disk (a b : M.Disk F r) (e : q.display a = q.display b) :
    ∃ W ∈ (M.fullK.component.atPoint (q.b (q.display a))).carrier,
      star a.1.val * W * b.1.val ∈ (M.fullK.component.normalizer F).carrier := by
  have he : (star a.1.val * b.1.val) (M.point b.2.val) = M.point a.2.val := by
    rw [mul_apply_eq_comp,← q.pose_image]
    have hx := q.unrotate a
    rw [e] at hx
    exact hx
  obtain ⟨U,hu,hn⟩ := Slice.endpoint_adjust h
    (M.fullK.component.mul (M.fullK.component.inv a.1.2) b.1.2) _ _ he
  refine ⟨_,Isotropy.conjugate_point a.1.2 hu (q.pose_image a.1 a.2.val).symm,?_⟩
  rw [← mul_assoc,← mul_assoc,M.fullK.component.left a.1.2,one_mul,mul_assoc]
  exact hn
end Orbit
end SymmetricPair
end
end PolarHeat
