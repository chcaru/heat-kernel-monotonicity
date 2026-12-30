/-
Rotation in a root plane sends a unit root vector infinitesimally to the negative root normal.
-/
import PolarHeat.RootInfinitesimal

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

omit [FiniteDimensional ℝ T] in
theorem unit_root : ∃ z ∈ M.joint i.1, ‖z‖ = 1 := by
  obtain ⟨w,hw,hn⟩ := M.witness i
  exact ⟨_,(M.joint i.1).smul_mem ‖w‖⁻¹ hw,norm_smul_inv_norm hn⟩

include hz

theorem rotation_in_flat : M.ad (M.rotationGen h i z) z ∈ F := by
  apply h.central
  intro v hv
  let x : F := ⟨v,hv⟩
  let A := M.rotationGen h i z
  rw [M.P_ad (M.rotation_mem h i z),commute_iff_eq,← sub_eq_zero,← Ring.lie_def]
  have he := Bracket.cyclic A (M.P z) (M.P x)
  rw [Bracket.flip (M.P z) (M.P x),M.root_bracket h i hz x,Bracket.neg_left,
    Bracket.smul_left,Bracket.self,smul_zero,neg_zero,add_zero,
    Bracket.flip (M.P x) A,Bracket.neg_left] at he
  unfold A at he
  rw [M.generator_bracket h i hz x,Bracket.smul_left,Bracket.self,smul_zero,
    neg_zero,add_zero] at he
  exact he

theorem rotation_return (hn : ‖z‖ = 1) :
    M.ad (M.rotationGen h i z) z = -(M.weight h i : T) := by
  let y : F := ⟨_,M.rotation_in_flat h i hz⟩
  have he : y = -M.weight h i := by
    apply ext_inner_right ℝ
    intro v
    have hc := M.ad_skew (M.rotation_mem h i z) z v
    rw [M.generator_action h i hz v,real_inner_smul_right,real_inner_self_eq_norm_sq,
      hn,one_pow,mul_one] at hc
    rw [inner_neg_left]
    exact eq_neg_of_add_eq_zero_right hc
  exact congrArg Subtype.val he

theorem rotation_bracket (hn : ‖z‖ = 1) :
    ⁅M.rotationGen h i z,M.P z⁆ = -M.P (M.weight h i) := by
  rw [← M.P_ad (M.rotation_mem h i z),M.rotation_return h i hz hn,map_neg]

end SymmetricPair
end
end PolarHeat
