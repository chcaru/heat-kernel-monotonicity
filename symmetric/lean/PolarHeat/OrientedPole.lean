/-
An oriented vector returns to the pole exactly at the prescribed periods, with no extra global identifications.
-/
import PolarHeat.OrientedDescent

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

open CartanMatrix
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

variable {D : CartanMatrix.System T G} {o : D.Orientation}

namespace MatchedPeriods
variable {M} (d : M.MatchedPeriods F o)
include d

variable [FiniteDimensional ℝ T]

theorem pole : M.point v = M.o ↔ o.Same 1 (D.shift v) := by
  constructor
  · intro h
    simpa only [D.shift_zero] using d.descend (M.point_zero.trans h.symm)
  intro h
  have hv : M.CentralAt (M.travel v) :=
    (M.central_mirror d.triples d.rigid (M.travel_mem v) (d.triples.moves v)).mpr
      (h.mirror.symm.trans D.mirror_zero)
  let s := Slice.pole M F
  obtain ⟨U,hu,ha⟩ := s.polar d.flat (show v ∈ s.space from Submodule.mem_top)
  have hx (W) (hw : W ∈ s.group.carrier) :
      D.mirror (D.shift (M.action W v)) = D.S :=
    (M.central_mirror d.triples d.rigid (M.travel_mem _) (d.triples.moves (M.action W v))).mp
      (M.central_rotate (s.group.subset hw) hv)
  have hr := o.connected s.conn s.group.one hu
    (p := fun _ => 1) (q := fun W => D.shift (M.action W v))
    continuousOn_const (D.shift_continuous.comp (M.continuous_action v)).continuousOn
    (fun _ _ => h.left) (fun _ _ => D.shift_mem _)
    (fun W hw => D.mirror_zero.trans (hx W hw).symm) (by rwa [M.action_one])
  have he : M.point (M.action U v) = M.o := (d.period ⟨_,ha⟩).mpr hr
  have hg := s.group.subset hu
  have hi : Function.Injective U := Function.LeftInverse.injective (g := fun y => star U y)
    (fun x => by change star U (U x) = x;rw [← mul_apply_eq_comp,(M.unitary hg.1).2];rfl)
  apply hi
  rw [hg.2,← M.point_action hg,he]

end MatchedPeriods

end SymmetricPair
end
end PolarHeat
