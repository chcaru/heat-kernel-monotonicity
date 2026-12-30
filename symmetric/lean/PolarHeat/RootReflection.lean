/-
Half a turn in a root plane acts on the whole flat by the associated orthogonal reflection.
-/
import PolarHeat.RootTurn
import PolarHeat.AdjointRotation
import PolarHeat.PolarConjugation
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

variable {z : T} (hz : z ∈ M.joint i.1)

open Real

def halfTurn (h : M.Flat F) (i : M.Root F) (z : T) :=
  flow (M.rotationGen h i z) (π / ‖M.weight h i‖)

theorem halfTurn_mem (z : T) : M.halfTurn h i z ∈ M.K :=
  M.K_path (M.rotation_mem h i z) _

include hz

theorem fixed_plane (v : F) (hv : ⟪M.weight h i,v⟫ = 0) :
    M.action (M.halfTurn h i z) v = v := by
  have he := M.generator_bracket h i hz v
  rw [hv,zero_smul,Ring.lie_def,sub_eq_zero] at he
  have hc : Commute (M.rotationGen h i z) (M.P v) := he
  apply M.inj
  rw [M.P_action (M.halfTurn_mem h i z)]
  exact M.conj_fixed (M.halfTurn_mem h i z).1 ((hc.smul_left _).exp_left)

theorem normal_reversed (hn : ‖z‖ = 1) :
    M.action (M.halfTurn h i z) (M.weight h i) = -(M.weight h i : T) := by
  let a := M.weight h i
  let K := M.rotationGen h i z
  have hb : ⁅K,M.P a⁆ = ‖a‖ • (‖a‖ • M.P z) := by
    rw [show K = _ from rfl,M.generator_bracket h i hz a,smul_smul,← sq]
    exact congrArg (fun t : ℝ => t • M.P z) (real_inner_self_eq_norm_sq a)
  have hc : ⁅K,‖a‖ • M.P z⁆ = -(‖a‖ • M.P a) := by
    rw [Bracket.smul_right,M.rotation_bracket h i hz hn,smul_neg]
  have he := plane hb hc (π / ‖a‖)
  rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (M.weight_ne h i)),cos_pi,sin_pi,
    zero_smul,add_zero,neg_one_smul,← M.inverse_flow (M.rotation_mem h i z).1] at he
  apply M.inj
  rw [M.P_action (M.halfTurn_mem h i z),map_neg]
  exact he

theorem reflects (hn : ‖z‖ = 1) (v : F) :
    M.action (M.halfTurn h i z) v = ((Mirror.mk (M.weight h i) 0).linear v : T) := by
  let a := M.weight h i
  let t := ⟪a,v⟫ / ‖a‖^2
  have hm : ⟪M.weight h i,v - t • a⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (M.weight_ne h i)))).symm
  have he := M.fixed_plane h i hz _ hm
  rw [Submodule.coe_sub,coe_smul_of_tower,map_sub,map_smul,M.normal_reversed h i hz hn] at he
  rw [Mirror.linear_eq,Submodule.coe_sub,coe_smul_of_tower]
  change M.action _ (v:T) = (v:T) - (2 * ⟪a,v⟫ / ‖a‖^2) • (a:T)
  rw [mul_div_assoc,mul_smul,two_smul,← sub_sub]
  rw [sub_eq_iff_eq_add.mp he,smul_neg]
  exact (sub_eq_add_neg _ _).symm

end SymmetricPair
end
end PolarHeat
