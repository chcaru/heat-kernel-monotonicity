/-
Lie brackets in the even stabilizer act by derivations of the tangent representation.
-/
import PolarHeat.RootTurn

namespace PolarHeat.Bracket
variable {R : Type} [Ring R]

theorem derive (a b c : R) : ⁅a,⁅b,c⁆⁆ = ⁅⁅a,b⁆,c⁆ + ⁅b,⁅a,c⁆⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

theorem action (a b c : R) : ⁅⁅a,b⁆,c⁆ = ⁅a,⁅b,c⁆⁆ - ⁅b,⁅a,c⁆⁆ := by
  rw [derive a b c,add_sub_cancel_right]

theorem sub_left (a b c : R) : ⁅a-b,c⁆ = ⁅a,c⁆ - ⁅b,c⁆ := by
  rw [sub_eq_add_neg,add_left,neg_left,sub_eq_add_neg]

theorem sub_right (a b c : R) : ⁅a,b-c⁆ = ⁅a,b⁆ - ⁅a,c⁆ := by
  rw [sub_eq_add_neg,add_right,neg_right,sub_eq_add_neg]

end PolarHeat.Bracket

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

theorem k_bracket (ha : A ∈ M.k) (hb : B ∈ M.k) : ⁅A,B⁆ ∈ M.k := by
  refine ⟨M.bracket ha.1 hb.1,?_⟩
  simp [Ring.lie_def,ha.2,hb.2]

theorem ad_bracket (ha : A ∈ M.k) (hb : B ∈ M.k) (v : T) :
    M.ad ⁅A,B⁆ v = M.ad A (M.ad B v) - M.ad B (M.ad A v) := by
  apply M.inj
  rw [M.P_ad (M.k_bracket ha hb),Bracket.action,map_sub,M.P_ad ha,M.P_ad hb,M.P_ad hb,M.P_ad ha]

theorem ad_commute (ha : A ∈ M.k) (hv : M.ad A v = 0) :
    ⁅A,M.P v⁆ = 0 := by rw [← M.P_ad ha,hv,map_zero]

theorem ad_derive (ha : A ∈ M.k) (v w : T) :
    ⁅A,⁅M.P v,M.P w⁆⁆ = ⁅M.P (M.ad A v),M.P w⁆ + ⁅M.P v,M.P (M.ad A w)⁆ := by
  rw [Bracket.derive,M.P_ad ha,M.P_ad ha]
end SymmetricPair
end
end PolarHeat
