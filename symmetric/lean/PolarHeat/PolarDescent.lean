/-
Continuous Weyl-invariant periodic data on a flat extend uniquely to invariant continuous functions.
-/
import PolarHeat.ClosedPose
import PolarHeat.RotInvariant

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

variable {Z : Type} [TopologicalSpace Z]

theorem descend {p : F → Z} (hc : Continuous p)
    (hp : ∀ a z, z ∈ M.periods h → p (a-z) = p a)
    (hw : ∀ g : Harmonic.group (M.roots h), ∀ b, p (g.val b) = p b) :
    ∃! f : X → Z, Continuous f ∧ q.RotInvariant f ∧ f ∘ q.chart F = p := by
  choose k v e using q.pose_surj h
  let f := fun x => p (v x)
  have he : ∀ (l : M.Rot) (b : F), f (q.pose l b) = p b := by
    intro l b
    obtain ⟨g,hg⟩ := q.pose_relation h (e (q.pose l b))
    exact (show p (v (q.pose l b)) = p (g.val b) by
      simpa only [sub_sub_cancel] using hp (g.val b) _ hg).trans (hw g b)
  obtain ⟨hi,hf⟩ := rot_of_pose h he
  refine ⟨f,⟨?_,hi,hf⟩,fun g hg => hg.2.1.ext h hi (hg.2.2.trans hf.symm)⟩
  let r := Metric.diam (univ : Set X)
  haveI := disk_compact M F r
  have hd : Continuous (fun z : M.Disk F r => q.display z) := q.display_cont
  apply (hd.isClosedMap.isQuotientMap hd (q.closed_pose h)).continuous_iff.mpr
  exact (hc.comp continuous_snd.subtype_val).congr fun z => (he z.1 z.2.val).symm
end Orbit
end SymmetricPair
end
end PolarHeat
