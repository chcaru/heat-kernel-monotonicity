/-
The period of a comparison is additive and independent of all choices modulo coroots.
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

theorem jump_self (e : (q.polarFrames h r).Link a a U) :
    q.jump h e ∈ corootSpan (M.roots h) :=
  (Slice.endpoint h a.2.val).coroot_shift h (U := U)
    ⟨q.self_link h e,e.normal.2⟩ a.2.val rfl

theorem jump_add (e : (q.polarFrames h r).Link a b U)
    (f : (q.polarFrames h r).Link b c V) :
    q.jump h (e.trans f) - (q.jump h e + q.jump h f) ∈ corootSpan (M.roots h) := by
  let k := M.fullK.component.onFlat (U := U) (F := F) e.normal
  have he : q.jump h (e.trans f) = q.jump h e + k (q.jump h f) := by
    apply Subtype.ext
    change M.action (U*V) c.2.val - (a.2.val:T) =
      M.action U b.2.val - (a.2.val:T) + M.action U (M.action V c.2.val - (b.2.val:T))
    rw [M.action_mul ((q.polarFrames h r).N.subset e.normal)
      ((q.polarFrames h r).N.subset f.normal),map_sub]
    abel
  rw [he,add_sub_add_left_eq_sub]
  exact (Slice.pole M F).coroot_shift h (U := U) e.normal _
    ((M.period_iff h _).mp (q.jump_period h f))

theorem jump_inverse (e : (q.polarFrames h r).Link a b U) :
    q.jump h e + q.jump h e.symm ∈ corootSpan (M.roots h) := by
  simpa using (corootSpan (M.roots h)).sub_mem
    (q.jump_self h (e.trans e.symm)) (q.jump_add h e e.symm)
end Orbit
end SymmetricPair
end
end PolarHeat
