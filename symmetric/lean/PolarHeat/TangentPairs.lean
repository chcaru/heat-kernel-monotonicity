/-
Nonzero second-order directions and the rotation action on them.
-/
import PolarHeat.CommutingSides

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

variable {ι : Type} [DecidableEq ι]

namespace RotationSeed
variable {M} {f : ι → T} {o b i j k l : ι} (d : M.RotationSeed f o b A)
include d

omit d in
abbrev _root_.PolarHeat.SymmetricPair.blade (M : SymmetricPair T H) (f : ι → T) (o : ι)
    (A : H →L[ℝ] H) (i j : ι) := M.ad (M.wing f o A i) (f j)

lemma blade_away (hi : i ≠ k) (hj : j ≠ k) (gi : i ≠ l) (gj : j ≠ l) :
    M.ad (M.wheel f i j) (M.blade f o A k l) = 0 := by
  rw [blade,d.move_tangent,d.move_away hi hj,M.ad_zero,d.away gi gj,map_zero,add_zero]

lemma blade_first (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    M.ad (M.wheel f i j) (M.blade f o A i k) = M.blade f o A j k := by
  rw [blade,d.move_tangent,d.move_first h,d.away hi hj,map_zero,add_zero]

lemma blade_origin (h : j ≠ o) : M.blade f o A o j ≠ 0 := by
  rw [blade,M.wing_origin]
  intro e
  have g := d.square h
  rw [e,map_zero] at g
  exact d.regular j (neg_eq_zero.mp g.symm)

lemma blade_ne (h : i ≠ j) : M.blade f o A i j ≠ 0 := by
  by_cases e : j = o
  · subst j;rw [blade,d.alternating,neg_ne_zero]
    exact d.blade_origin h
  by_cases g : i = o
  · subst i;exact d.blade_origin e
  intro z
  apply d.blade_origin e
  rw [← d.blade_first g h (Ne.symm e),z,map_zero]

end RotationSeed

end SymmetricPair
end
end PolarHeat
