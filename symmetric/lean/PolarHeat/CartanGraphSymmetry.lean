/-
Conjugation by the two point symmetries reverses just the common odd part.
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

lemma self_star : star L.S = L.S := by
  have h : star L.S * L.S = 1 := L.orthogonal.1
  calc
    star L.S = star L.S * (L.S * L.S) := by rw [L.square,mul_one]
    _ = L.S := by rw [← mul_assoc,h,one_mul]

lemma reflection (h : Commute (A-L.P v) L.S) :
    L.S * A * L.S - L.P (-v) = A - L.P v := by
  have he := congrArg (fun Y => Y * L.S) h.eq
  rw [mul_assoc,L.square,mul_one,mul_sub,sub_mul,L.odd,neg_mul,mul_assoc (L.P _),L.square,
    mul_one] at he
  rw [map_neg]
  exact he.symm

lemma graph_symmetry (h : (A,C) ∈ L.graph R) :
    (L.S * A * L.S,R.S * C * R.S) ∈ L.graph R := by
  obtain ⟨v,hv⟩ := h
  refine ⟨-v,?_⟩
  change (L.S * A * L.S - L.P (-v),R.S * C * R.S - R.P (-v)) ∈ L.even R
  rw [L.reflection (A := A) (L.even_commute R hv),
    R.reflection (A := C) (R.even_commute L (L.even_swap R hv))]
  exact hv

end System

end CartanMatrix
end
end PolarHeat
