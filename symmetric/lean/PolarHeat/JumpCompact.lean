/-
On the compact frame comparisons the period is a continuous map into a discrete space.
-/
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

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {F : Submodule ℝ T} (h : M.Flat F)

open Set PolarQuotient Metric
variable [FiniteDimensional ℝ T] {r : ℝ} {a b c : M.Disk F r}

variable [CompactSpace X]

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]

omit [IsZLattice ℝ (M.periods h)] in
theorem jump_compact (r : ℝ) (P : F → Prop)
    (D : Set (Frames.Triples (M.Disk F r) H))
    (hd : D ⊆ (q.polarFrames h r).links)
    (he : ∀ a b U, ∀ e : (q.polarFrames h r).Link a b U,
      ((a,b),U) ∈ D ↔ P (q.jump h e)) : IsCompact D := by
  let Z := (q.polarFrames h r).links
  let f : Z → M.periods h := fun z => ⟨q.jump h z.2,q.jump_period h z.2⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    change Continuous (fun z : Z => M.action z.val.2 z.val.1.2.2.val -
      (z.val.1.1.2.val:T))
    exact (M.action_cont.comp (show Continuous (fun z : Z =>
      (z.val.2,(z.val.1.2.2.val:T))) by fun_prop)).sub (by fun_prop)
  haveI := isCompact_iff_compactSpace.mp (q.polarFrames h r).compact
  have hc : IsCompact (f ⁻¹' {x | P x.val}) :=
    ((isClosed_discrete _).preimage hf).isCompact
  have ht : D = Subtype.val '' (f ⁻¹' {x | P x.val}) := by
    ext z
    refine ⟨fun hz => ⟨⟨z,hd hz⟩,(he _ _ _ (hd hz)).mp hz,rfl⟩,?_⟩
    rintro ⟨z,hz,rfl⟩
    exact (he _ _ _ z.2).mpr hz
  rw [ht]
  exact hc.image continuous_subtype_val
end Orbit
end SymmetricPair
end
end PolarHeat
