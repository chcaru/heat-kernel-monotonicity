/-
A vector sharing its endpoint with a flat vector induces the same orientation even on a singular slice.
-/
import PolarHeat.SliceOrientation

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

theorem from_axis (x : F) (he : M.point x = M.point w) :
    o.Same (D.shift x) (D.shift w) := by
  let s := Slice.endpoint d.flat x
  have hw : w ∈ s.space := by
    have hh := M.odd_along (M.travel_mem w) (M.travel_commute (Commute.refl (M.P w)))
    rw [M.same_symmetry (M.travel_mem w) (M.travel_mem x) he.symm] at hh
    exact hh
  obtain ⟨U,hu,ha⟩ := s.polar d.flat hw
  have hz (z : H) (Z : M.Slice F z) (h : z = M.point w) (hU : U ∈ Z.group.carrier) :
      o.Same (D.shift w) (D.shift (M.action U w)) := by
    subst z
    exact d.stabilize Z hU
  refine (d.in_flat x ⟨_,ha⟩ ?_).trans (hz _ s he hu).symm
  change M.point x = M.point (M.action U w)
  rw [M.point_action (s.group.subset hu),← he,s.fixes U hu]

end MatchedPeriods

end SymmetricPair
end
end PolarHeat
