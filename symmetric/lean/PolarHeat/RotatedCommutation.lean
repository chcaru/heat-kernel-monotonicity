/-
A first and second derivative of a vanishing commutator under simultaneous rotations.
-/
import PolarHeat.SixRotation
import PolarHeat.TangentBianchi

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

theorem rotated_commute (h : A ∈ M.k) (hu : M.ad A (M.ad A u) = -u)
    (hv : M.ad A (M.ad A v) = -v) (hc : ⁅M.P u,M.P v⁆ = 0) :
    ⁅M.P (M.ad A u),M.P (M.ad A v)⁆ = 0 := by
  have e := congrArg (fun z : H →L[ℝ] H => ⁅A,⁅A,z⁆⁆) hc
  rw [M.ad_derive h,Bracket.add_right,M.ad_derive h,M.ad_derive h,
    hu,hv,map_neg,map_neg,Bracket.neg_left,Bracket.neg_right,hc,neg_zero,zero_add,add_zero,
    Bracket.zero_right,Bracket.zero_right] at e
  apply smul_right_injective (H →L[ℝ] H) (two_ne_zero (α := ℝ))
  dsimp only
  rw [two_smul,smul_zero,e]

end SymmetricPair
end
end PolarHeat
