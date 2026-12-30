/-
Every product of translations gives a point of the oriented image.
-/
import PolarHeat.OrientedOrbitInjection
import PolarHeat.CartanWords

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

include q

theorem onto {C : Op G} (h : D.Word C) : ∃ x, o.Same (D.shift x) C := by
  induction h with
  | one =>
    refine ⟨0,?_⟩
    rw [D.shift_zero]
    exact o.refl (one_mem _)
  | @step v A _ ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨_,_,b⟩ := q.compact_choices
    obtain ⟨y,_,hy⟩ := b _ (M.mul (M.travel_mem v) (M.travel_mem x))
    exact ⟨_,(d.translate q v x (v := y) hy).trans (hx.move (D.shift_mem v))⟩

theorem move_exp (x y z : T) :
    q.move (M.travel x) (q.exp y) = q.exp z ↔ o.Same (D.shift x * D.shift y) (D.shift z) := by
  obtain ⟨a,ha,_⟩ := q.shortest (q.move (M.travel x) (q.exp y))
  have he : M.point a = M.travel x (M.point y) := by
    rw [← q.image,ha,q.action (M.travel_mem _),q.image]
  have h := d.translate q x y he
  rw [← ha,d.exponential q]
  exact ⟨h.symm.trans,h.trans⟩

end MatchedPeriods

end SymmetricPair
end
end PolarHeat
