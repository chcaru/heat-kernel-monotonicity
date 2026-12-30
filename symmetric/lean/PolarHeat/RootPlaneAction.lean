/-
When twice a root is absent the same-root commutators act by ordinary skew plane rotations.
-/
import PolarHeat.RootTransition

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

variable (ha : a ≠ 0) (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace a)
    (gap : M.Missing (a+a))
include ha hu hv gap

theorem same_spin (h : M.Flat F) : M.spin a u v = -⟪u,v⟫ • (a:T) := by
  have ht := M.spin_mem ha ha hu hv gap
  rw [sub_self,M.root_zero h] at ht
  let z : F := ⟨_,ht⟩
  have e : z = -⟪u,v⟫ • a := by
    apply ext_inner_right ℝ
    intro x
    have hd := M.spin_skew a u x v
    rw [M.spin_flat ha hu,real_inner_smul_left,real_inner_comm (M.spin a u v) (x:T)] at hd
    rw [real_inner_smul_left]
    change ⟪M.spin a u v,(x:T)⟫ = _
    linarith
  exact congrArg Subtype.val e

theorem fixed_flat (x : F) : M.ad ⁅M.gen a u,M.gen a v⁆ x = 0 := by
  apply M.inj
  rw [M.P_ad (M.k_bracket (M.gen_mem ..) (M.gen_mem ..)),M.gen_comm ha ha hu hv,
    M.spin_swap ha ha hu hv gap,sub_self,map_zero]

theorem plane_action (h : M.Flat F) (hz : z ∈ M.rootSpace a) :
    M.ad ⁅M.gen a u,M.gen a v⁆ z =
      ‖a‖^2 • (⟪u,z⟫ • v - ⟪v,z⟫ • u) := by
  rw [M.ad_bracket (M.gen_mem ..) (M.gen_mem ..)]
  change M.spin a u (M.spin a v z) - M.spin a v (M.spin a u z) = _
  rw [M.same_spin ha hv hz gap h,M.same_spin ha hu hz gap h,map_smul,map_smul,
    M.spin_flat ha hu,M.spin_flat ha hv,real_inner_self_eq_norm_sq]
  module
end SymmetricPair
end
end PolarHeat
