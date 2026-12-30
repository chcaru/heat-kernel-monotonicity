/-
Equality of reflected planes with a specified orientation.
-/
import PolarHeat.CartanOrientation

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

namespace Orientation
variable {L} (o : L.Orientation) {J K : Op H}

structure Same (A B : Op H) : Prop where
  left : A ∈ unitary (Op H)
  right : B ∈ unitary (Op H)
  mirror : L.mirror A = L.mirror B
  positive : o.sign (star A * B) = 1

lemma law (ha : A ∈ unitary (Op H)) (hb : B ∈ unitary (Op H))
    (hj : J ∈ unitary (Op H)) (h : L.mirror A = L.mirror B) (g : L.mirror B = L.mirror J) :
    o.sign (star A * J) = o.sign (star A * B) * o.sign (star B * J) := by
  rw [← o.mul (mul_mem (star_unitary ha) hb) (mul_mem (star_unitary hb) hj)
    ((L.rel_commutes ha hb).mpr h.symm) ((L.rel_commutes hb hj).mpr g.symm),
    ← mul_assoc,mul_assoc (star A),hb.2,mul_one]

lemma refl (ha : A ∈ unitary (Op H)) : o.Same A A :=
  ⟨ha,ha,rfl,by rw [ha.1,o.one]⟩

lemma signs (ha : A ∈ unitary (Op H)) (hb : B ∈ unitary (Op H))
    (h : L.mirror A = L.mirror B) :
    o.sign (star A * B) = 1 ∨ o.sign (star A * B) = -1 :=
  o.value (mul_mem (star_unitary ha) hb) ((L.rel_commutes ha hb).mpr h.symm)

end Orientation

end System

end CartanMatrix
end
end PolarHeat
