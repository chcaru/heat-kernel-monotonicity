/-
Conjugation transports matrix products, commutation and the tangent action.
-/
import PolarHeat.IsotropyAction

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

def conj (U A : H →L[ℝ] H) := U * A * star U

theorem conj_one (A : H →L[ℝ] H) : conj 1 A = A := by simp [conj]

theorem conj_mul (U V A : H →L[ℝ] H) : conj (U*V) A = conj U (conj V A) := by
  simp only [conj,star_mul,mul_assoc]

theorem conj_neg (U A : H →L[ℝ] H) : conj U (-A) = -conj U A := by
  simp [conj]

theorem conj_back (hu : U ∈ M.G) (A : H →L[ℝ] H) :
    conj (star U) (conj U A) = A := by
  rw [← conj_mul,(M.unitary hu).2,conj_one]

theorem conj_inj (hu : U ∈ M.G) : Function.Injective (conj U) :=
  Function.LeftInverse.injective (M.conj_back hu)

theorem conj_prod (hu : U ∈ M.G) (A B : H →L[ℝ] H) :
    conj U (A * B) = conj U A * conj U B := by
  simp only [conj]
  rw [mul_assoc (U*A) (star U),← mul_assoc (star U),← mul_assoc (star U),(M.unitary hu).2]
  simp only [one_mul,mul_assoc]

theorem conj_commute (hu : U ∈ M.G) :
    Commute (conj U A) (conj U B) ↔ Commute A B := by
  rw [commute_iff_eq,commute_iff_eq,← M.conj_prod hu,← M.conj_prod hu,(M.conj_inj hu).eq_iff]

theorem conj_fixed (hu : U ∈ M.G) (hc : Commute U A) : conj U A = A := by
  rw [conj,hc.eq,mul_assoc,(M.unitary hu).1,mul_one]

theorem conj_apply (hu : U ∈ M.G) (A : H →L[ℝ] H) (z : H) :
    conj U A (U z) = U (A z) := by
  rw [conj,mul_apply_eq_comp,← mul_apply_eq_comp (star U) U,(M.unitary hu).2]
  rfl

theorem action_commute (hu : U ∈ M.K) :
    Commute (M.P (M.action U v)) (M.P (M.action U w)) ↔ Commute (M.P v) (M.P w) := by
  rw [M.P_action hu,M.P_action hu]
  exact M.conj_commute hu.1

end SymmetricPair
end
end PolarHeat
