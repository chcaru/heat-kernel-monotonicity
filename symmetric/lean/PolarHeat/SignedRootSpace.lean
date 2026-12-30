/-
Root spaces for signed frequencies, including zero, and their canonical rotation generators.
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

def freq (a : F) : F × F → ℝ := fun p => ⟪a,p.1⟫ * ⟪a,p.2⟫

def rootSpace (a : F) := M.joint (freq a)

theorem mem_root : u ∈ M.rootSpace a ↔ ∀ x y : F,
    M.jac x y u = (⟪a,x⟫ * ⟪a,y⟫) • u := M.mem_joint

theorem root_neg (a : F) : M.rootSpace (-a) = M.rootSpace a := by
  have he : freq (-a) = freq a := by ext;simp [freq]
  rw [rootSpace,rootSpace,he]

theorem root_zero (h : M.Flat F) : M.rootSpace (0:F) = F := by
  rw [rootSpace,show freq (0:F) = 0 by ext;simp [freq],M.joint_zero h]

def rescaled (a : F) := (‖a‖^2)⁻¹ • a

theorem dual_pair (ha : a ≠ 0) : ⟪a,rescaled a⟫ = 1 := by
  rw [rescaled,real_inner_smul_right,real_inner_self_eq_norm_sq,inv_mul_cancel₀
    (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))]

def gen (a : F) (u : T) := ⁅M.P (rescaled a),M.P u⁆
def spin (a : F) (u : T) := M.ad (M.gen a u)
theorem gen_mem (a : F) (u : T) : M.gen a u ∈ M.k := M.bracket_mem ..

theorem P_spin (a : F) (u v : T) : M.P (M.spin a u v) = ⁅M.gen a u,M.P v⁆ :=
  M.P_ad (M.gen_mem a u) v

theorem spin_skew (a : F) (u v w : T) : ⟪v,M.spin a u w⟫ + ⟪M.spin a u v,w⟫ = 0 :=
  M.ad_skew (M.gen_mem a u) v w

theorem spin_flat (ha : a ≠ 0) (hu : u ∈ M.rootSpace a) (x : F) :
    M.spin a u x = ⟪a,x⟫ • u := by
  have he := M.mem_root.mp hu x (rescaled a)
  rw [dual_pair ha,mul_one] at he
  exact he

theorem gen_flat (ha : a ≠ 0) (hu : u ∈ M.rootSpace a) (x : F) :
    ⁅M.gen a u,M.P x⁆ = ⟪a,x⟫ • M.P u := by
  rw [← M.P_spin,M.spin_flat ha hu,map_smul]

theorem flat_gen (ha : a ≠ 0) (hu : u ∈ M.rootSpace a) (x : F) :
    ⁅M.P x,M.P u⁆ = ⟪a,x⟫ • M.gen a u := by
  let t := ⟪a,x⟫
  have he : ⟪a,x - t • rescaled a⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,dual_pair ha,mul_one,sub_self]
  have hc := M.mem_root.mp hu (x - t • rescaled a) (x - t • rescaled a)
  rw [he,zero_mul,zero_smul] at hc
  have hh := (M.jac_kernel.mp hc).eq
  rw [Submodule.coe_sub,coe_smul_of_tower,map_sub,map_smul,sub_mul,mul_sub,smul_mul_assoc,
    mul_smul_comm] at hh
  rw [gen,Ring.lie_def,Ring.lie_def,smul_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mp hh
end SymmetricPair
end
end PolarHeat
