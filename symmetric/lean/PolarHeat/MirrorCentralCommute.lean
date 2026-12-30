/-
A reflected strongly orthogonal pair forces commutative rotations on a reversed root space.
-/
import PolarHeat.MixedCentralCommute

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

theorem mirror_commute (ha : a ≠ 0) (hc : c ≠ 0)
    (hg : M.Missing (a+a)) (hp : M.Missing (a+c)) (hm : M.Missing (a-c))
    (hU : U ∈ M.K) (he : ∀ w ∈ M.rootSpace b, M.action U w = -w)
    (hd : ∀ u ∈ M.rootSpace a, M.action U u ∈ M.rootSpace c)
    (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace a)
    (hy : y ∈ M.rootSpace a) (hz : z ∈ M.rootSpace a) (hw : w ∈ M.rootSpace b) :
    M.ad ⁅M.P u,M.P v⁆ (M.ad ⁅M.P y,M.P z⁆ w) =
      M.ad ⁅M.P y,M.P z⁆ (M.ad ⁅M.P u,M.P v⁆ w) := by
  have ht := M.inactive_commute ha hc hu hv hg hp hm (hd _ hy) (hd _ hz) w
  rwa [M.transport_rotation ha hy hz hg hU he hw,M.transport_rotation ha hy hz hg hU he
    ((M.central_rotation ha hu hv hg).preserves hw)] at ht

end SymmetricPair
end
end PolarHeat
