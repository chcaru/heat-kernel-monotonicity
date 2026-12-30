/-
Products of the elementary geodesic translations.
-/
import PolarHeat.CartanFlatShift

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

inductive Word : Op H → Prop
  | one : Word 1
  | step (v : T) {A : Op H} : Word A → Word (L.shift v * A)

lemma single (v : T) : L.Word (L.shift v) := by
  simpa only [mul_one] using Word.step v (Word.one (L := L))

variable {L}

lemma Word.mem (h : L.Word A) : A ∈ unitary (Op H) := by
  induction h with
  | one => exact one_mem _
  | step v _ ih => exact mul_mem (L.shift_mem v) ih

lemma Word.mul (h : L.Word A) (g : L.Word B) : L.Word (A*B) := by
  induction h with
  | one => rwa [one_mul]
  | step v _ ih => rw [mul_assoc]; exact Word.step v ih

lemma Word.inv (h : L.Word A) : L.Word (star A) := by
  induction h with
  | one => rw [star_one];exact Word.one
  | step v _ ih =>
    rw [star_mul,← L.shift_neg]
    exact ih.mul (L.single _)

end System

end CartanMatrix
end
end PolarHeat
