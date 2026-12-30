/-
A matched pair sends every commuting flat to a commuting flat.
-/
import PolarHeat.OrientedConnectedSign

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

namespace System
variable (L : System T H) (R : System T G)
    {A B : Op H} {C D : Op G} {u v : T}

lemma shift_zero : L.shift 0 = 1 := by rw [shift,map_zero,NormedSpace.exp_zero]

lemma shift_continuous : Continuous L.shift := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (Op H)
  exact NormedSpace.exp_continuous.comp L.P.continuous

lemma shift_add (h : Commute (L.P u) (L.P v)) : L.shift (u+v) = L.shift u * L.shift v := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (Op H)
  rw [shift,shift,shift,map_add]
  exact NormedSpace.exp_add_of_commute h

variable {L R} (e : L.SameTriples R)
include e

lemma SameTriples.commutes (h : Commute (L.P u) (L.P v)) : Commute (R.P u) (R.P v) := by
  have he := R.bracket L u v
  rw [Ring.lie_def (L.P u),h.eq,sub_self] at he
  rw [commute_iff_eq,← sub_eq_zero,← Ring.lie_def]
  exact e.swap.detect he

end System

end CartanMatrix
end
end PolarHeat
