/-
A comparison of two frames at the same orbit point gives an actual period of the flat.
-/
import PolarHeat.DiskComparison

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

def polarFrames (h : M.Flat F) (r : ℝ) : M.Frames (M.Disk F r) X where
  proj := q.display
  cont := q.display_cont
  g a := a.1.val
  continuous := continuous_subtype_val.comp continuous_fst
  mem a := M.fullK.component.subset a.1.2
  stab x := M.fullK.component.atPoint (q.b x)
  N := M.fullK.component.normalizer F
  graph := by
    haveI := disk_compact M F r
    exact M.fullK.component.point_graph (X := M.Disk F r × M.Disk F r)
      (u := fun z => q.b (q.display z.1))
      (q.continuous.comp (q.display_cont.comp continuous_fst))
  compare := q.compare_disk h

lemma linked (e : (q.polarFrames h r).Link a b U) :
    U (M.point b.2.val) = M.point a.2.val := by
  obtain ⟨h',-,W,hw,rfl⟩ := e
  change q.display a = q.display b at h'
  have hw' : W (q.b (q.display a)) = q.b (q.display a) := (M.fullK.component.point hw).2
  change (star a.1.val * W * b.1.val) (M.point b.2.val) = _
  rw [mul_apply_eq_comp,← q.pose_image,mul_apply_eq_comp]
  change star a.1.val (W (q.b (q.display b))) = _
  rw [← h',hw',q.unrotate]

lemma self_link (e : (q.polarFrames h r).Link a a U) :
    U ∈ (M.fullK.component.atPoint (M.point a.2.val)).carrier := by
  obtain ⟨-,-,W,hw,rfl⟩ := e
  have he := Isotropy.conjugate_point (M.fullK.component.inv a.1.2) hw (q.unrotate a)
  rw [star_star] at he
  exact he

def jump (e : (q.polarFrames h r).Link a b U) :=
  M.fullK.component.onFlat (F := F) (U := U) e.normal b.2.val - a.2.val

theorem jump_period (e : (q.polarFrames h r).Link a b U) : q.jump h e ∈ M.periods h := by
  apply (M.period_diff h _ _).mpr
  change M.point (M.action U b.2.val) = M.point a.2.val
  rw [M.point_action ((q.polarFrames h r).N.subset e.normal),q.linked h e]
end Orbit
end SymmetricPair
end
end PolarHeat
