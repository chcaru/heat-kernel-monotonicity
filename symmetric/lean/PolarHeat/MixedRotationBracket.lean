/-
A plane-rotation commutator is a nonzero multiple of the remaining plane rotation.
-/
import PolarHeat.ThreeOrthogonalVectors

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

namespace StringStep
variable {M} (r : M.StringStep a b) (h : M.Flat F)
include r h

theorem commutator (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace a)
    (hw : w ∈ M.rootSpace a) (hn : ‖u‖ = 1) (huv : ⟪u,v⟫ = 0)
    (huw : ⟪u,w⟫ = 0) (hvw : ⟪v,w⟫ = 0) :
    ⁅⁅M.P u,M.P v⁆,⁅M.P u,M.P w⁆⁆ = ‖a‖^2 • ⁅M.gen a v,M.gen a w⁆ := by
  rw [M.ad_derive (M.bracket_mem ..),← M.gen_pair r.left r.left hu hv r.twice,
    M.plane_action r.left hu hv r.twice h hu,M.plane_action r.left hu hv r.twice h hw,
    real_inner_self_eq_norm_sq,hn,one_pow,one_smul,real_inner_comm u,huv,huw,hvw,
    zero_smul,zero_smul,sub_zero,sub_zero,smul_zero,map_zero,
    Bracket.zero_right,add_zero,map_smul,Bracket.smul_left,
    M.gen_pair r.left r.left hv hw r.twice]

end StringStep
end SymmetricPair
end
end PolarHeat
