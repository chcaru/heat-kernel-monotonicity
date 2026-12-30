/-
Cyclic identity for three arbitrary tangent generators.
-/
import PolarHeat.StabilizerDerivation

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

variable {ι κ : Type} {D : ι → κ → T} {p q l r : ι}

lemma tangent_bianchi (x y z : T) :
    M.ad ⁅M.P x,M.P y⁆ z = M.ad ⁅M.P x,M.P z⁆ y - M.ad ⁅M.P y,M.P z⁆ x := by
  apply M.inj
  rw [map_sub,M.P_ad (M.bracket_mem ..),M.P_ad (M.bracket_mem ..),
    M.P_ad (M.bracket_mem ..),Bracket.action]
  simp only [Ring.lie_def]
  abel

lemma ad_zero (x : T) : M.ad 0 x = 0 := by rw [ad_eq,Bracket.zero_left,map_zero]

end SymmetricPair
end
end PolarHeat
