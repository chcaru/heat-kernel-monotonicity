/-
Strongly orthogonal roots have commuting bracket actions.
-/
import PolarHeat.MixedCentralRotation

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

theorem inactive_rotation (ha : a ≠ 0) (hc : c ≠ 0)
    (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace a)
    (hg : M.Missing (a+a)) (hp : M.Missing (a+c)) (hm : M.Missing (a-c))
    (hy : y ∈ M.rootSpace c) :
    M.ad ⁅M.P u,M.P v⁆ y = 0 := by
  rw [← M.gen_pair ha ha hu hv hg,M.ad_bracket (M.gen_mem ..) (M.gen_mem ..)]
  change M.spin a u (M.spin a v y) - M.spin a v (M.spin a u y) = 0
  rw [M.spin_vanish ha hc hv hy hp hm,M.spin_vanish ha hc hu hy hp hm,map_zero,map_zero,sub_zero]

theorem inactive_commute (ha : a ≠ 0) (hc : c ≠ 0)
    (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace a)
    (hg : M.Missing (a+a)) (hp : M.Missing (a+c)) (hm : M.Missing (a-c))
    (hy : y ∈ M.rootSpace c) (hz : z ∈ M.rootSpace c) (w : T) :
    M.ad ⁅M.P u,M.P v⁆ (M.ad ⁅M.P y,M.P z⁆ w) =
      M.ad ⁅M.P y,M.P z⁆ (M.ad ⁅M.P u,M.P v⁆ w) := by
  apply sub_eq_zero.mp
  rw [← M.ad_bracket (M.bracket_mem ..) (M.bracket_mem ..),
    M.ad_derive (M.bracket_mem ..),M.inactive_rotation ha hc hu hv hg hp hm hy,
    M.inactive_rotation ha hc hu hv hg hp hm hz,map_zero,Bracket.zero_left,
    Bracket.zero_right,zero_add]
  apply M.inj
  rw [M.P_ad M.k.zero_mem,Bracket.zero_left,map_zero]

end SymmetricPair
end
end PolarHeat
