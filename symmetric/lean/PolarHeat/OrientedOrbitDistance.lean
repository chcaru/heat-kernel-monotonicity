/-
Intrinsic distance is the minimum translation norm between the corresponding oriented matrix points.
-/
import PolarHeat.OrientedOrbitImage
import PolarHeat.FactorLogarithms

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

variable {M} [FiniteDimensional ℝ T] {X : Type} [MetricSpace X] [CompactSpace X]
    (q : M.Orbit X)

namespace MatchedPeriods
variable (d : M.MatchedPeriods F o)
include d

include q in
theorem distance (x y : T) :
    IsLeast {r : ℝ | ∃ z : T, o.Same (D.shift x * D.shift z) (D.shift y) ∧ r = ‖z‖}
      (dist (q.exp x) (q.exp y)) := by
  let g := q.move (M.travel x)
  have hg : g q.o = q.exp x := q.inj (by rw [q.action (M.travel_mem _),q.center,q.image];rfl)
  constructor
  · obtain ⟨z,hz,hn⟩ := q.shortest (g.symm (q.exp y))
    have he : g (q.exp z) = q.exp y := by rw [hz,g.apply_symm_apply]
    refine ⟨_,(d.move_exp q x z y).mp he,?_⟩
    rw [hn,← g.dist_eq q.o (g.symm (q.exp y)),hg,g.apply_symm_apply]
  rintro r ⟨z,hz,rfl⟩
  have he : g (q.exp z) = q.exp y := (d.move_exp q x z y).mpr hz
  rw [← he,← hg,g.dist_eq]
  exact q.exp_bound _

end MatchedPeriods

end SymmetricPair
end
end PolarHeat
