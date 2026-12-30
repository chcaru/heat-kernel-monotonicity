/-
Two arbitrary exponential representatives of a common point have the same orientation.
-/
import PolarHeat.EndpointOrientation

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

theorem descend (he : M.point v = M.point w) :
    o.Same (D.shift v) (D.shift w) := by
  let s := Slice.pole M F
  obtain ⟨U,hu,ha⟩ := s.polar d.flat (show v ∈ s.space from Submodule.mem_top)
  have hx (W) (hw : W ∈ s.group.carrier) :
      M.point (M.action W v) = M.point (M.action W w) := by
    rw [M.point_action (s.group.subset hw),M.point_action (s.group.subset hw),he]
  have hr := o.connected s.conn hu s.group.one
    (p := fun W => D.shift (M.action W v)) (q := fun W => D.shift (M.action W w))
    (D.shift_continuous.comp (M.continuous_action v)).continuousOn
    (D.shift_continuous.comp (M.continuous_action w)).continuousOn
    (fun _ _ => D.shift_mem _) (fun _ _ => D.shift_mem _)
    (fun W hw => d.reflection (hx W hw))
    (d.from_axis ⟨_,ha⟩ (hx U hu))
  rwa [M.action_one,M.action_one] at hr

end MatchedPeriods

end SymmetricPair
end
end PolarHeat
