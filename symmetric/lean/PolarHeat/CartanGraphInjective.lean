/-
Projection onto either representation is faithful on the comparison space.
-/
import PolarHeat.CartanComparisonSpace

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

variable {L R} (e : L.SameTriples R)
include e

lemma SameTriples.kernel (h : (A,0) ∈ L.graph R) : A = 0 := by
  obtain ⟨v,hv⟩ := h
  change (A - L.P v,0 - R.P v) ∈ L.even R at hv
  rw [zero_sub] at hv
  have hc : Commute (-R.P v) R.S := R.even_commute L (L.even_swap R hv)
  have he : v = 0 := R.separates (by simpa using hc.neg_left)
  rw [he,map_zero,map_zero,neg_zero,sub_zero] at hv
  exact e.detect hv

lemma SameTriples.compare (h : (A,C) ∈ L.graph R) (g : (B,D) ∈ L.graph R) :
    A = B ↔ C = D := by
  have hh : (A-B,C-D) ∈ L.graph R := (L.graph R).sub_mem h g
  constructor
  · intro he
    rw [he,sub_self] at hh
    exact sub_eq_zero.mp (e.swap.kernel (L.graph_swap R hh))
  intro he
  rw [he,sub_self] at hh
  exact sub_eq_zero.mp (e.kernel hh)

end System

end CartanMatrix
end
end PolarHeat
