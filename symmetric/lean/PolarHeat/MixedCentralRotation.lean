/-
Brackets in a reduced root space preserve every root space and have equivariant action under isotropy.
-/
import PolarHeat.RootTurnTransfer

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

theorem central_rotation (ha : a ≠ 0) (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace a)
    (hg : M.Missing (a+a)) : M.Centralizer F ⁅M.P u,M.P v⁆ := by
  rw [← M.gen_pair ha ha hu hv hg]
  exact M.central_pair ha hu hv hg

theorem transport_rotation (ha : a ≠ 0) (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace a)
    (hg : M.Missing (a+a)) (hU : U ∈ M.K)
    (he : ∀ w ∈ M.rootSpace b, M.action U w = -w) (hw : w ∈ M.rootSpace b) :
    M.ad ⁅M.P (M.action U u),M.P (M.action U v)⁆ w = M.ad ⁅M.P u,M.P v⁆ w := by
  have ht := M.bracket_action hU u v w
  rw [he _ hw,map_neg,he _ ((M.central_rotation ha hu hv hg).preserves hw)] at ht
  exact neg_injective ht

end SymmetricPair
end
end PolarHeat
