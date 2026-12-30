/-
Commutation with every plane rotation gives the rank-one commutator identity.
-/
import PolarHeat.CentralizerLine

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

variable {D : T →L[ℝ] T}

theorem plane_comm (h : M.Flat F) (ha : a ≠ 0) (hg : M.Missing (a+a))
    (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace a) (hw : w ∈ M.rootSpace a)
    (hd : D w ∈ M.rootSpace a)
    (hc : ∀ A, M.Centralizer F A → ∀ w, M.ad A (D w) = D (M.ad A w)) :
    ⟪u,D w⟫ • v - ⟪v,D w⟫ • u = ⟪u,w⟫ • D v - ⟪v,w⟫ • D u := by
  have he := hc _ (M.central_pair ha hu hv hg) w
  rw [M.plane_action ha hu hv hg h hd,M.plane_action ha hu hv hg h hw,map_smul,
    map_sub,map_smul,map_smul] at he
  exact smul_right_injective _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)) he

end SymmetricPair
end
end PolarHeat
