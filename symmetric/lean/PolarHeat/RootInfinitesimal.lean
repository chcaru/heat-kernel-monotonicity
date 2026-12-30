/-
The bracket of a root vector with flat translations defines a single infinitesimal rotation.
-/
import PolarHeat.RestrictedWeights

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

variable {z : T} (hz : z ∈ M.joint i.1)

def normal (h : M.Flat F) (i : M.Root F) : F :=
  (‖M.weight h i‖^2)⁻¹ • M.weight h i

theorem normal_inner : ⟪M.weight h i,M.normal h i⟫ = 1 := by
  rw [normal,real_inner_smul_right,real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (M.weight_ne h i)))]

def rotationGen (h : M.Flat F) (i : M.Root F) (z : T) : H →L[ℝ] H :=
  ⁅M.P (M.normal h i),M.P z⁆

theorem rotation_mem (z : T) : M.rotationGen h i z ∈ M.k :=
  M.bracket_mem _ _

include hz

theorem root_commute (v : F) (hv : ⟪M.weight h i,v⟫ = 0) :
    Commute (M.P v) (M.P z) := by
  rw [← M.jac_kernel,M.root_eq h i hz v v,hv,mul_zero,zero_smul]

theorem root_bracket (v : F) :
    ⁅M.P v,M.P z⁆ = ⟪M.weight h i,v⟫ • M.rotationGen h i z := by
  let t := ⟪M.weight h i,v⟫
  let a := M.normal h i
  have ha : ⟪M.weight h i,v - t • a⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,show ⟪M.weight h i,a⟫ = 1 from M.normal_inner h i,
      mul_one,sub_self]
  have hc := (M.root_commute h i hz _ ha).eq
  rw [Submodule.coe_sub,coe_smul_of_tower,map_sub,map_smul,sub_mul,mul_sub,smul_mul_assoc,
    mul_smul_comm] at hc
  change ⁅M.P v,M.P z⁆ = t • ⁅M.P a,M.P z⁆
  rw [Ring.lie_def,Ring.lie_def,smul_sub]
  exact (sub_eq_sub_iff_sub_eq_sub.mp hc)

theorem generator_action (v : F) :
    M.ad (M.rotationGen h i z) v = ⟪M.weight h i,v⟫ • z := by
  have he := M.root_eq h i hz v (M.normal h i)
  rw [M.normal_inner,mul_one] at he
  exact he

theorem generator_bracket (v : F) :
    ⁅M.rotationGen h i z,M.P v⁆ = ⟪M.weight h i,v⟫ • M.P z := by
  rw [← M.P_ad (M.rotation_mem h i z),M.generator_action h i hz,map_smul]

end SymmetricPair
end
end PolarHeat
