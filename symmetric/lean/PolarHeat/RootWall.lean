/-
The root rotation fixes the remote wall pointwise with the precise pi normalization.
-/
import PolarHeat.RootPlane
import PolarHeat.RootFrame
import PolarHeat.RootBlocks
import PolarHeat.Mirror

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
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] (i : M.Root F)

open Deck Real

theorem mirror_weight :
    (Mirror.mk (M.roots h i).a 0).linear = (Mirror.mk (M.weight h i) 0).linear := by
  rw [Mirror.linear,Mirror.linear]
  change (ℝ ∙ ((π:ℝ)⁻¹ • M.weight h i))ᗮ.reflection = _
  exact congrArg (fun W : Submodule ℝ F => Wᗮ.reflection) (span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero pi_ne_zero)) _)

theorem mirror_axis :
    (Mirror.mk (axis (M.roots h) i) 0).linear = (Mirror.mk (M.weight h i) 0).linear := by
  rw [← M.mirror_weight h i,Mirror.linear,Mirror.linear]
  let a := (M.roots h i).a
  have ha : ‖a‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (M.roots_ne h i))
  change (ℝ ∙ ((‖a‖^2)⁻¹ • a))ᗮ.reflection = _
  exact congrArg (fun W : Submodule ℝ F => Wᗮ.reflection) (span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero ha)) _)

theorem axis_pairing (v : F)
    (he : ⟪axis (M.roots h) i,v⟫ = ‖axis (M.roots h) i‖^2) :
    ⟪M.weight h i,v⟫ = π := by
  let a := (M.roots h i).a
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr (M.roots_ne h i)
  change ⟪(‖a‖^2)⁻¹ • a,v⟫ = ‖(‖a‖^2)⁻¹ • a‖^2 at he
  rw [real_inner_smul_left,norm_smul,Real.norm_of_nonneg (by positivity)] at he
  have hi : ⟪a,v⟫ = 1 := by
    field_simp at he
    exact he
  rw [← M.pairing h i v,hi,mul_one]

theorem fixes_wall {z : T} (hz : z ∈ M.joint i.1) (v : F)
    (he : ⟪axis (M.roots h) i,v⟫ = ‖axis (M.roots h) i‖^2) (t : ℝ) :
    flow (M.rotationGen h i z) t (M.point v) = M.point v := by
  apply flow_fixed
  rw [M.generator_endpoint h i hz v,M.axis_pairing h i v he,sin_pi,zero_smul]

end SymmetricPair
end
end PolarHeat
