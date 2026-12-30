/-
The curvature condition for a round factor follows from root isolation and polar alignment.
-/
import PolarHeat.IsolatedDimension
import PolarHeat.FullCosineRule
import PolarHeat.SimultaneousAlignment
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
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {x y : F} {i : M.Root F}

open Deck Real
variable {j : M.Root F}

variable (hi : isolated (M.roots h) i)
include hi

theorem solo_jac (hx : x ∈ block (M.roots h) i) (hn : ‖x‖ = ‖M.weight h i‖⁻¹)
    (hw : w ∈ M.tangentBlock h i) (ho : ⟪(x:T),w⟫ = 0) :
    M.jac x x w = w := by
  obtain ⟨t,ht⟩ := M.solo h hi hx
  have hp := norm_pos_iff.mpr (M.weight_ne h i)
  have hu : t ≠ 0 := by
    intro e
    rw [ht,e,zero_smul,norm_zero] at hn
    exact (inv_pos.mpr hp).ne hn
  have hh : ⟪(M.weight h i:T),w⟫ = 0 := by
    rw [ht,coe_smul_of_tower,real_inner_smul_left] at ho
    exact (mul_eq_zero.mp ho).resolve_left hu
  have he : |⟪M.weight h i,x⟫| = 1 := by
    rw [ht,real_inner_smul_right,real_inner_self_eq_norm_sq,abs_mul,
      abs_of_nonneg (sq_nonneg ‖M.weight h i‖),sq,← mul_assoc]
    rw [ht,norm_smul,Real.norm_eq_abs] at hn
    rw [hn,inv_mul_cancel₀ hp.ne']
  rw [M.root_eq h i (M.solo_perp h hi hw hh),← sq,← sq_abs,he,one_pow,one_smul]

theorem spherical_block :
    M.Spherical (M.tangentBlock h i) (‖M.weight h i‖⁻¹) := by
  refine ⟨inv_pos.mpr (norm_pos_iff.mpr (M.weight_ne h i)),?_⟩
  intro a ha hn b hb ho
  obtain ⟨U,hu,x,hx,he⟩ := M.side_align h (M.block_partition h i) ha
  have hk := (M.supported _).subset hu
  have hx' : ‖x‖ = ‖M.weight h i‖⁻¹ :=
    (congrArg norm he.symm).trans ((M.action_norm hk _).trans hn)
  have ht := M.jac_action hk a a b
  rw [he,M.solo_jac h hi hx hx' (M.supported_mem hu hb)
    (by rw [← he,M.action_inner hk,ho])] at ht
  exact (M.rotate hk).injective ht.symm

end SymmetricPair
end
end PolarHeat
