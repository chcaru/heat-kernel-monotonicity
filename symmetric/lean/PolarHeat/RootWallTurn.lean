/-
The reflection on the flat given by a unit vector in a reduced root space.
-/
import PolarHeat.OscillatorHalfTurn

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

open Real

def turn (a : F) (v : T) := flow (M.gen a v) (π/‖a‖)

theorem turn_mem (a : F) (v : T) : M.turn a v ∈ M.K := M.K_path (M.gen_mem ..) _

theorem turn_fix (ha : a ≠ 0) (hv : v ∈ M.rootSpace a) (x : F) (hx : ⟪a,x⟫ = 0) :
    M.action (M.turn a v) x = x := by
  have he := M.gen_flat ha hv x
  rw [hx,zero_smul,Ring.lie_def,sub_eq_zero] at he
  have hc : Commute (M.gen a v) (M.P x) := he
  apply M.inj
  rw [M.P_action (M.turn_mem a v)]
  exact M.conj_fixed (M.turn_mem a v).1 ((hc.smul_left _).exp_left)

theorem turn_neg (h : M.Flat F) (ha : a ≠ 0) (hv : v ∈ M.rootSpace a)
    (hn : ‖v‖ = 1) (hg : M.Missing (a+a)) :
    M.action (M.turn a v) a = -(a:T) := by
  apply M.action_reverse (M.gen_mem ..) (norm_pos_iff.mpr ha)
  change M.spin a v (M.spin a v a) = _
  rw [M.spin_flat ha hv,map_smul,M.same_spin ha hv hv hg h,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hn]
  module

end SymmetricPair
end
end PolarHeat
