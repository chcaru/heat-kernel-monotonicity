/-
An odd tangent subspace in a real orthogonal representation.
-/
import PolarHeat.SkewMatrixFlow

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

structure System (T H : Type) [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] where
  P : T →L[ℝ] Op H
  inj : Function.Injective P
  skew : ∀ v, Skew (P v)
  S : Op H
  square : S*S = 1
  orthogonal : S ∈ unitary (Op H)
  odd : ∀ v, S * P v = -(P v * S)

namespace System
variable (L : System T H) (R : System T G)

def SameTriples : Prop := ∀ x y z, ∃ w : T,
  ⁅⁅L.P x,L.P y⁆,L.P z⁆ = L.P w ∧ ⁅⁅R.P x,R.P y⁆,R.P z⁆ = R.P w

theorem SameTriples.swap {L : System T H} {R : System T G} (e : L.SameTriples R) :
    R.SameTriples L := by
  intro x y z
  obtain ⟨w,h,k⟩ := e x y z
  exact ⟨_,k,h⟩

lemma separates {v : T} (h : Commute (L.P v) L.S) : v = 0 := by
  have he := L.odd v
  rw [← h.eq] at he
  have ht : L.P v * L.S = 0 := by
    apply smul_right_injective (Op H) (two_ne_zero (α := ℝ))
    simpa only [two_smul,smul_zero] using (eq_neg_iff_add_eq_zero.mp he)
  apply L.inj
  rw [map_zero,← mul_one (L.P v),← L.square,← mul_assoc,ht,zero_mul]

end System

end CartanMatrix
end
end PolarHeat
