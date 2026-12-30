/-
The product of the skew rotations for strongly orthogonal roots is symmetric.
-/
import PolarHeat.RootScalarAction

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

theorem spin_product (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ∈ M.rootSpace a)
    (hv : v ∈ M.rootSpace b) (hp : M.Missing (a+b)) (hm : M.Missing (a-b)) (w : T) :
    M.spin a u (M.spin b v w) = M.spin b v (M.spin a u w) := by
  have he := M.gen_transition ha hb hu hv hp hm.1
  rw [M.spin_vanish ha hb hu hv hp hm,gen,map_zero,Bracket.zero_right] at he
  have ht : ⁅M.gen a u,M.gen b v⁆ = 0 := by
    rw [M.gen_pair ha hb hu hv hp]
    exact neg_eq_zero.mp he.symm
  apply sub_eq_zero.mp
  have ht' := M.ad_bracket (M.gen_mem a u) (M.gen_mem b v) w
  rw [ht] at ht'
  apply M.inj
  change M.P (M.ad _ (M.ad _ w) - M.ad _ (M.ad _ w)) = M.P 0
  rw [← ht',M.P_ad M.k.zero_mem,Bracket.zero_left,map_zero]

theorem spin_product_symmetric (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ∈ M.rootSpace a)
    (hv : v ∈ M.rootSpace b) (hp : M.Missing (a+b)) (hm : M.Missing (a-b)) (w z : T) :
    ⟪M.spin a u (M.spin b v w),z⟫ = ⟪w,M.spin a u (M.spin b v z)⟫ := by
  rw [M.spin_product ha hb hu hv hp hm z]
  linarith [M.spin_skew a u (M.spin b v w) z,M.spin_skew b v w (M.spin a u z)]

end SymmetricPair
end
end PolarHeat
