/-
The infinitesimal centralizer preserves every restricted root space and differentiates its transitions.
-/
import PolarHeat.StringRotation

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

/-- An even infinitesimal motion fixing the flat pointwise. -/
structure Centralizer (F : Submodule ℝ T) (A : H →L[ℝ] H) : Prop where
  mem : A ∈ M.k
  flat : ∀ x : F, M.ad A x = 0

theorem central_pair (ha : a ≠ 0) (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace a)
    (gap : M.Missing (a+a)) : M.Centralizer F ⁅M.gen a u,M.gen a v⁆ :=
  ⟨M.k_bracket (M.gen_mem ..) (M.gen_mem ..),M.fixed_flat ha hu hv gap⟩

namespace Centralizer
variable {M} (e : M.Centralizer F A)
include e

theorem bracket (d : M.Centralizer F B) : M.Centralizer F ⁅A,B⁆ := by
  refine ⟨M.k_bracket e.mem d.mem,?_⟩
  intro x
  rw [M.ad_bracket e.mem d.mem,d.flat,e.flat,map_zero,map_zero,sub_zero]

theorem comm (x : F) (u : T) : ⁅A,⁅M.P x,M.P u⁆⁆ = ⁅M.P x,M.P (M.ad A u)⁆ := by
  rw [M.ad_derive e.mem,e.flat,map_zero,Bracket.zero_left,zero_add]

theorem preserves (hu : u ∈ M.rootSpace a) : M.ad A u ∈ M.rootSpace a := by
  apply M.mem_root.mpr
  intro x y
  have he := congrArg (M.ad A) (M.mem_root.mp hu x y)
  rw [map_smul] at he
  rw [← he]
  apply M.inj
  rw [M.P_ad e.mem,M.P_jac,M.P_jac,Bracket.derive A,e.comm,M.ad_commute e.mem (e.flat x),
    Bracket.zero_right,add_zero]

theorem with_gen (a : F) (u : T) : ⁅A,M.gen a u⁆ = M.gen a (M.ad A u) :=
  e.comm _ u

theorem with_spin (a : F) (u v : T) :
    M.ad A (M.spin a u v) = M.spin a (M.ad A u) v + M.spin a u (M.ad A v) := by
  apply M.inj
  rw [M.P_ad e.mem,M.P_spin,Bracket.derive,e.with_gen,← M.P_ad e.mem,map_add,M.P_spin,M.P_spin]

end Centralizer
end SymmetricPair
end
end PolarHeat
