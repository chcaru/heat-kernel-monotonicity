/-
Use the interior margin of the disk to lift rotations and logarithms jointly continuously.
-/
import PolarHeat.LiftedFlat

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

theorem up_cont : Continuous (fun t : M.Rot × F => d.up q t.1 t.2) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨z,hz,hm⟩ := d.near t.2
  let A := {a : M.Rot × F | ‖a.2-z‖ < d.r}
  have ha : A ∈ 𝓝 t :=
    (isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const).mem_nhds hm
  apply ContinuousOn.continuousAt _ ha
  rw [continuousOn_iff_continuous_restrict]
  let f : A → M.Disk F d.r := fun a =>
    (a.val.1,⟨a.val.2-z,by rw [mem_closedBall,dist_zero_right];exact a.property.le⟩)
  have hf : Continuous f :=
    (continuous_subtype_val.fst).prodMk
      ((continuous_subtype_val.snd.sub continuous_const).subtype_mk _)
  exact ((d.model q).quotient.continuous.comp hf).congr (fun a =>
    ((d.up_eq_disk q a.val.1 a.val.2 (f a).2).mpr
      (by change a.val.2-(a.val.2-z) ∈ Q; rwa [sub_sub_cancel])).symm)

theorem up_surj (y : (d.model q).Space) : ∃ k : M.Rot, ∃ v : F, d.up q k v = y := by
  obtain ⟨a,rfl⟩ := (d.model q).onto y
  exact ⟨a.1,a.2.val,d.up_lift q a⟩
end Panel
end Orbit
end SymmetricPair
end
end PolarHeat
