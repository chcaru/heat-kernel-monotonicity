/-
A continuous detector for the two orientations over a reflection, multiplicative on the stabilizer.
-/
import PolarHeat.CartanEqualReflections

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

structure Orientation where
  sign : Op H → ℝ
  continuous : Continuous sign
  one : sign 1 = 1
  value : ∀ {A}, A ∈ unitary (Op H) → Commute A L.S → sign A = 1 ∨ sign A = -1
  mul : ∀ {A B}, A ∈ unitary (Op H) → B ∈ unitary (Op H) →
    Commute A L.S → Commute B L.S → sign (A*B) = sign A * sign B

lemma commutes (ha : A ∈ unitary (Op H)) : Commute A L.S ↔ L.mirror A = L.S := by
  constructor
  · intro h
    rw [mirror,h.eq,mul_assoc,ha.2,mul_one]
  intro h
  rw [commute_iff_eq,← mul_one (A * L.S),← ha.1,← mul_assoc]
  exact congrArg (fun Z => Z * A) h

lemma star_unitary (ha : A ∈ unitary (Op H)) : star A ∈ unitary (Op H) :=
  ⟨by rw [star_star];exact ha.2,by rw [star_star];exact ha.1⟩

lemma rel_commutes (ha : A ∈ unitary (Op H)) (hb : B ∈ unitary (Op H)) :
    Commute (star A * B) L.S ↔ L.mirror B = L.mirror A := by
  rw [L.commutes (mul_mem (star_unitary ha) hb),← L.mirror_equal ha]

end System

end CartanMatrix
end
end PolarHeat
