/-
A half turn interchanges the two mixed frequencies.
-/
import PolarHeat.RootWallTurn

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

theorem turn_preimage (h : M.Flat F) (ha : a ≠ 0) (hv : v ∈ M.rootSpace a)
    (hn : ‖v‖ = 1) (hg : M.Missing (a+a)) (hb : ⟪b,a⟫ = 0) (x : F) :
    ∃ y : F, M.action (M.turn a v) y = x ∧ ⟪b+a,y⟫ = ⟪b-a,x⟫ := by
  let t := ⟪a,x⟫/‖a‖^2
  let z := x - t • a
  have hz : ⟪a,z⟫ = 0 := by
    rw [show z = _ from rfl,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))).symm
  refine ⟨z-t • a,?_,?_⟩
  · rw [Submodule.coe_sub,coe_smul_of_tower,map_sub,map_smul,M.turn_fix ha hv _ hz,
      M.turn_neg h ha hv hn hg,smul_neg,sub_neg_eq_add]
    exact congrArg Subtype.val (sub_add_cancel x (t • a))
  conv_rhs => rhs; rw [show x = z + t • a from (sub_add_cancel ..).symm]
  simp only [inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,hz,real_inner_smul_right,hb]
  ring

end SymmetricPair
end
end PolarHeat
