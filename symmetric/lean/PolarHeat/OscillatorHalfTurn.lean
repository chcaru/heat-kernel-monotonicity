/-
An isotropy generator whose square is a scalar on a vector reverses it at the half turn.
-/
import PolarHeat.ShortRotationSquare
import PolarHeat.RootReflection
import PolarHeat.RootTransport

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

open Real

theorem action_reverse {d : ℝ} (ha : A ∈ M.k) (hd : 0 < d)
    (hu : M.ad A (M.ad A u) = -(d^2) • u) :
    M.action (flow A (π/d)) u = -u := by
  let C := d⁻¹ • M.P (M.ad A u)
  have hb : ⁅A,M.P u⁆ = d • C := by
    rw [← M.P_ad ha,show C = _ from rfl,smul_inv_smul₀ hd.ne']
  have hc : ⁅A,C⁆ = -(d • M.P u) := by
    rw [show C = _ from rfl,Bracket.smul_right,← M.P_ad ha,hu,map_smul,smul_smul,
      mul_neg,sq,inv_mul_cancel_left₀ hd.ne',neg_smul]
  have he := plane hb hc (π/d)
  rw [div_mul_cancel₀ _ hd.ne',cos_pi,sin_pi,zero_smul,add_zero,neg_one_smul,
    ← M.inverse_flow ha.1] at he
  apply M.inj
  rw [M.P_action (M.K_path ha _),map_neg]
  exact he

end SymmetricPair
end
end PolarHeat
