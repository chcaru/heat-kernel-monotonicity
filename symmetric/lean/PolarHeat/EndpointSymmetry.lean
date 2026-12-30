/-
Point symmetries transported to a common endpoint agree. Brackets of odd directions there fix it infinitesimally.
-/
import PolarHeat.PolarConjugation

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

theorem same_symmetry (hu : U ∈ M.G) (hv : V ∈ M.G) (h : U M.o = V M.o) :
    conj U M.S = conj V M.S := by
  have hi := M.mul (M.inv hv) hu
  have ht : (star V * U) M.o = M.o := by
    rw [mul_apply_eq_comp,h,← mul_apply_eq_comp,(M.unitary hv).2]
    rfl
  apply M.conj_inj (M.inv hv)
  rw [← conj_mul,M.conj_back hv,M.conj_fixed hi (M.natural hi ht)]

theorem fixes (hv : V ∈ M.G) (ha : A ∈ M.g)
    (hc : Commute A (conj V M.S)) : A (V M.o) = 0 := by
  have hh := (M.conj_commute (M.inv hv)).mpr hc
  rw [M.conj_back hv] at hh
  have ht := (M.even (M.stable (M.inv hv) ha)).mpr hh
  change conj (star V) A M.o = 0 at ht
  have hu : conj V (conj (star V) A) = A := by
    rw [← conj_mul,(M.unitary hv).1,conj_one]
  rw [← hu,M.conj_apply hv,ht,map_zero]

omit [FiniteDimensional ℝ H] in
theorem odd_bracket {C : H →L[ℝ] H} (ha : C * A = -(A*C)) (hb : C * B = -(B*C)) :
    Commute ⁅A,B⁆ C := by
  rw [commute_iff_eq,Ring.lie_def,mul_sub,sub_mul,← mul_assoc,← mul_assoc C,ha,hb,
    neg_mul,neg_mul,mul_assoc _ C,mul_assoc _ C,ha,hb,mul_neg,mul_neg,
    neg_neg,neg_neg,mul_assoc,mul_assoc B]

theorem odd_along (hu : U ∈ M.G) (hc : Commute U (M.P v)) :
    conj U M.S * M.P v = -(M.P v * conj U M.S) := by
  have he := congrArg (conj U) (M.anti v)
  rw [M.conj_prod hu,conj_neg,M.conj_prod hu,M.conj_fixed hu hc] at he
  exact he

theorem odd_transport (hu : U ∈ M.K) (hv : V ∈ M.G) (hc : Commute V (M.P v)) :
    conj (U*V) M.S * M.P (M.action U v) = -(M.P (M.action U v) * conj (U*V) M.S) := by
  have he := congrArg (conj U) (M.odd_along hv hc)
  rw [M.conj_prod hu.1,conj_neg,M.conj_prod hu.1,← conj_mul] at he
  rw [M.P_action hu]
  exact he

end SymmetricPair
end
end PolarHeat
