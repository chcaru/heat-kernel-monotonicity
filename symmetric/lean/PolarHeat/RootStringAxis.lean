/-
The positive mixed component of a short-root rotation.
-/
import PolarHeat.RootBracketRotate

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

variable {r : ℝ} {X Y Z : F} (hr : 0 < r)
    (gap : ∀ v : F, 2*r < ‖v‖^2 → M.Missing v)
    (hx : ‖X‖^2 = r) (hy : ‖Y‖^2 = r)
    (hxy : ⟪X,Y⟫ = 0)

theorem spin_flip (a : F) (u v : T) : M.spin (-a) u v = - M.spin a u v := by
  apply M.inj
  simp only [map_neg,M.P_spin,gen,rescaled,norm_neg,smul_neg,Submodule.coe_neg,
    Bracket.neg_left]

variable [FiniteDimensional ℝ T]

include hr gap hx hy hxy in
theorem axis_return (h : M.Flat F) (hv : v ∈ M.rootSpace Y) (hn : ‖v‖ = 1)
    (he : finrank ℝ (M.rootSpace (X+Y)) = finrank ℝ (M.rootSpace X))
    (hu : u ∈ M.rootSpace X) :
    M.spin Y v (M.spin Y v u - M.spin X u v) = -r • u := by
  have hs := M.axis_string hr gap hx hy hxy
  have ht := hs.return_sum h hv hn (by rw [add_sub_cancel_right];exact he)
    (y := u) (by rwa [add_sub_cancel_right])
  rwa [add_sub_cancel_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_comm X,hxy,zero_add,hy] at ht

end SymmetricPair
end
end PolarHeat
