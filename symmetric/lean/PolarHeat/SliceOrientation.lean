/-
Rotations within a connected slice stabilizer preserve the orientation at its fixed endpoint.
-/
import PolarHeat.MatchedPeriods
import PolarHeat.SliceAlignment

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

theorem stabilize (s : M.Slice F (M.point v)) (hu : U ∈ s.group.carrier) :
    o.Same (D.shift v) (D.shift (M.action U v)) := by
  have ha (W : Op H) (hw : W ∈ s.group.carrier) :
      M.point v = M.point (M.action W v) := by
    rw [M.point_action (s.group.subset hw),s.fixes W hw]
  exact o.connected s.conn s.group.one hu
    (p := fun _ => D.shift v) (q := fun W => D.shift (M.action W v))
    continuousOn_const (D.shift_continuous.comp (M.continuous_action v)).continuousOn
    (fun _ _ => D.shift_mem _) (fun _ _ => D.shift_mem _)
    (fun W hw => d.reflection (ha W hw)) (by rw [M.action_one];exact o.refl (D.shift_mem _))

end MatchedPeriods

end SymmetricPair
end
end PolarHeat
