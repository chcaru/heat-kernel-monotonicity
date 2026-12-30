/-
Every flat period translates all sheets continuously, independent of polar frame.
-/
import PolarHeat.LiftContinuity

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

theorem plus_respects (hu : (d.model q).rel u v)
    {z : F} (hz : z ∈ M.periods h) :
    (d.model q).rel (d.plus u z) (d.plus v z) := by
  obtain ⟨U,e⟩ := (q.polarFrames h d.r).link_exists (a := u) (b := v)
    ((d.model q).respects hu)
  let f := d.plus_link q e.symm hz
  apply (d.plus_mem q f.symm hz).mpr
  have hi := (q.sheet_test h d.lo e.symm).mp ((d.model q).rel.symm hu)
  have hp : q.jump h f = q.jump h e.symm - z -
      ((d.reduce (v.2.val+z)).val - (v.2.val+z)) := by
    let k := M.fullK.component.onFlat (F := F) (U := star U) e.symm.normal
    change k u.2.val - (d.reduce (v.2.val+z)).val = k u.2.val - v.2.val - z - _
    abel
  have hm : q.jump h f + z ∈ Q := by
    rw [hp,show ∀ a b : F, a-z-b+z = a-b by intros;abel]
    exact Q.sub_mem hi (d.small _)
  simpa using Q.sub_mem (d.lo (q.jump_inverse h f)) hm

def translate {z : F} (hz : z ∈ M.periods h) : (d.model q).Space → (d.model q).Space :=
  Quotient.lift (fun a => (d.model q).lift (d.plus a z))
    (fun _ _ h => (d.model q).lift_eq.mpr (d.plus_respects q h hz))

theorem translate_cont {z : F} (hz : z ∈ M.periods h) :
    Continuous (d.translate q hz) := by
  apply (d.model q).quotient.continuous_iff.mpr
  exact (d.up_cont q).comp (continuous_fst.prodMk (continuous_snd.subtype_val.add continuous_const))

theorem translate_up {z : F} (hz : z ∈ M.periods h) (k : M.Rot) (v : F) :
    d.translate q hz (d.up q k v) = d.up q k (v+z) := by
  change d.up q k ((d.reduce v).val+z) = _
  rw [d.up_eq,add_sub_add_right_eq_sub]
  exact d.small v
end Panel
end Orbit
end SymmetricPair
end
end PolarHeat
