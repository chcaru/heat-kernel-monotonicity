/-
The flat period calculation controls all exponential identifications on the compact orbit.
-/
import PolarHeat.PairedTranslation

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

theorem endpoints (v w : T) : M.point v = M.point w ↔ o.Same (D.shift v) (D.shift w) := by
  refine ⟨d.descend,fun h => ?_⟩
  obtain ⟨_,_,b⟩ := q.compact_choices
  obtain ⟨x,_,hx⟩ := b _ (M.mul (M.travel_mem (-v)) (M.travel_mem w))
  have he := d.translate q (-v) w (v := x) hx
  rw [D.shift_neg] at he
  have hp := d.pole.mpr (h.relative.trans he.symm)
  change M.point x = M.travel (-v) (M.point w) at hx
  rw [M.travel_neg,hp] at hx
  have hg := congrArg (M.travel v) hx
  rwa [← mul_apply_eq_comp,(M.unitary (M.travel_mem v)).1] at hg

theorem exponential (v w : T) : q.exp v = q.exp w ↔ o.Same (D.shift v) (D.shift w) := by
  rw [← d.endpoints q,← q.image,← q.image,q.inj.eq_iff]

end MatchedPeriods

end SymmetricPair
end
end PolarHeat
