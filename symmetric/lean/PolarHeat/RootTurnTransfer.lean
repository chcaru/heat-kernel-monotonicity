/-
Transport of a whole mixed root space by the transverse half turn.
-/
import PolarHeat.RootTurnPairing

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

theorem turn_transfer (h : M.Flat F) (ha : a ≠ 0) (hv : v ∈ M.rootSpace a)
    (hn : ‖v‖ = 1) (hg : M.Missing (a+a)) (hb : ⟪b,a⟫ = 0)
    (hu : u ∈ M.rootSpace (b+a)) :
    M.action (M.turn a v) u ∈ M.rootSpace (b-a) := by
  rw [M.mem_root]
  intro x y
  obtain ⟨x',hx,hx'⟩ := M.turn_preimage h ha hv hn hg hb x
  obtain ⟨y',hy,hy'⟩ := M.turn_preimage h ha hv hn hg hb y
  rw [← hx,← hy, M.jac_action (M.turn_mem a v),M.mem_root.mp hu x' y',map_smul,hx',hy']

theorem bracket_action (hU : U ∈ M.K) (u v w : T) :
    M.ad ⁅M.P (M.action U u),M.P (M.action U v)⁆ (M.action U w) =
      M.action U (M.ad ⁅M.P u,M.P v⁆ w) :=
  M.jac_action hU w u v

end SymmetricPair
end
end PolarHeat
