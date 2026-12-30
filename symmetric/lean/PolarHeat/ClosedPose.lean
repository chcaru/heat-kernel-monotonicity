/-
Describe the fibers of the polar map by the affine Weyl action and bound the needed radius.
-/
import PolarHeat.ConnectedNormalizer
import PolarHeat.FlatJump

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

open Metric Set Harmonic
variable [CompactSpace X] [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]

theorem pose_relation {k l : M.Rot} {a b : F} (he : q.pose k a = q.pose l b) :
    ∃ g : Harmonic.group (M.roots h), g.val b - a ∈ M.periods h := by
  let r := max ‖a‖ ‖b‖
  let z : M.Disk F r := ⟨k,a,mem_closedBall_zero_iff.mpr (le_max_left _ _)⟩
  let z' : M.Disk F r := ⟨l,b,mem_closedBall_zero_iff.mpr (le_max_right _ _)⟩
  obtain ⟨W,hw,hu⟩ := q.compare_disk h z z' he
  let e : (q.polarFrames h r).Link z z' (star k.val * W * l.val) := ⟨he,hu,W,hw,rfl⟩
  exact ⟨⟨_,(Slice.pole M F).weyl_normalizer h hu⟩,q.jump_period h e⟩

omit [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)] in
include h in
theorem closed_pose :
    Function.Surjective (fun a : M.Disk F (Metric.diam (univ : Set X)) => q.display a) := by
  intro x
  obtain ⟨v,rfl,hv⟩ := q.shortest x
  obtain ⟨U,hu,hf⟩ := (Slice.pole M F).polar h (show v ∈ ⊤ from trivial)
  have hU : U ∈ M.fullK.component.carrier := hu
  have hN : ‖M.action U v‖ ≤ Metric.diam (univ : Set X) := by
    rw [M.action_norm (M.fullK.component.subset hU),hv]
    exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  refine ⟨⟨⟨star U,M.fullK.component.inv hU⟩,⟨_,hf⟩,mem_closedBall_zero_iff.mpr hN⟩,?_⟩
  change q.move (star U) (q.exp (M.action U v)) = q.exp v
  rw [q.natural (M.fullK.component.subset hU),q.inverse (M.fullK.component.subset hU).1]
end Orbit
end SymmetricPair
end
end PolarHeat
