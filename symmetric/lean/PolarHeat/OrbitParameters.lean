/-
Rotations of a single flat parametrize the compact matrix orbit.
-/
import PolarHeat.SymmetricOrbit
import PolarHeat.SliceCoroot

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

open Set PolarQuotient Metric

abbrev Rot (M : SymmetricPair T H) := M.fullK.component.carrier
abbrev Disk (M : SymmetricPair T H) (F : Submodule ℝ T) (r : ℝ) :=
  M.Rot × closedBall (0:F) r

namespace Orbit
variable (q : M.Orbit X) {U V : H →L[ℝ] H} {F : Submodule ℝ T}
    (h : M.Flat F) {r : ℝ} {a b c : M.Disk F r}

def pose (k : M.Rot) (v : F) := q.move k.val (q.exp v)

theorem pose_image (k : M.Rot) (v : F) : q.b (q.pose k v) = k.val (M.point v) := by
  rw [pose,q.action (M.fullK.component.subset k.2).1,q.image]

theorem pose_cont [CompactSpace X] :
    Continuous (fun z : M.Rot × F => q.pose z.1 z.2) := by
  apply (q.continuous.isClosedEmbedding q.inj).isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def,q.pose_image]
  exact (continuous_subtype_val.comp continuous_fst).clm_apply
    (M.smooth_point.continuous.comp (continuous_subtype_val.comp continuous_snd))

include h in
theorem pose_surj [FiniteDimensional ℝ T] (x : X) :
    ∃ k : M.Rot, ∃ v : F, q.pose k v = x := by
  obtain ⟨v,rfl,-⟩ := q.shortest x
  obtain ⟨U,hu,hf⟩ := (Slice.pole M F).polar h (show v ∈ ⊤ from trivial)
  have hU : U ∈ M.fullK.component.carrier := hu
  refine ⟨⟨star U,M.fullK.component.inv hU⟩,⟨_,hf⟩,?_⟩
  change q.move (star U) (q.exp (M.action U v)) = q.exp v
  rw [q.natural (M.fullK.component.subset hU),q.inverse (M.fullK.component.subset hU).1]

def display (a : M.Disk F r) : X := q.pose a.1 a.2.val

theorem display_cont [CompactSpace X] :
    Continuous (fun a : M.Disk F r => q.display a) :=
  q.pose_cont.comp (continuous_fst.prodMk continuous_snd.subtype_val)
end Orbit
end SymmetricPair
end
end PolarHeat
