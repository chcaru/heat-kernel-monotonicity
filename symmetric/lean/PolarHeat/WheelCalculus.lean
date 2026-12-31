/-
Basic action and commutators of the rotation operators.
-/
import PolarHeat.RotationSeed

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

lemma fst (h : i ≠ j) : M.ad (M.wheel f i j) (f i) = f j := by
  rw [d.action,if_pos rfl,if_neg h.symm,sub_zero]

lemma snd (h : i ≠ j) : M.ad (M.wheel f i j) (f j) = - f i := by
  rw [d.action,if_neg h,if_pos rfl,zero_sub]

lemma away (hi : i ≠ k) (hj : j ≠ k) : M.ad (M.wheel f i j) (f k) = 0 := by
  rw [d.action,if_neg hi,if_neg hj,sub_self]

lemma fork (h : i ≠ j) (g : i ≠ k) :
    ⁅M.wheel f i j,M.wheel f i k⁆ = M.wheel f j k := by
  by_cases e : j = k
  · subst k;rw [Bracket.self, wheel,Bracket.self]
  rw [M.ad_derive (M.bracket_mem ..),d.fst h,d.away g e,map_zero,Bracket.zero_right,add_zero]

lemma chain (h : i ≠ j) (g : i ≠ k) (e : j ≠ k) :
    ⁅M.wheel f i j,M.wheel f k i⁆ = M.wheel f k j := by
  rw [M.ad_derive (M.bracket_mem ..),d.away g e,d.fst h,map_zero,Bracket.zero_left,zero_add]

lemma split (hi : i ≠ k) (hj : j ≠ k) (gi : i ≠ l) (gj : j ≠ l) :
    ⁅M.wheel f i j,M.wheel f k l⁆ = 0 := by
  rw [M.ad_derive (M.bracket_mem ..),d.away hi hj,d.away gi gj,map_zero,
    Bracket.zero_left,Bracket.zero_right,add_zero]

end RotationSeed

end SymmetricPair
end
end PolarHeat
