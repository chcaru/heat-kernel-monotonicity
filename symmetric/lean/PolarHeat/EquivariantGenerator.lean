/-
The transported generators transform by exactly the same rotation matrices as the tangent frame.
-/
import PolarHeat.MeridianSquare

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

lemma move_second (h : i ≠ j) :
    ⁅M.wheel f i j,M.wing f o A j⁆ = - M.wing f o A i := by
  rw [wheel,Bracket.flip (M.P (f i)),Bracket.neg_left,d.move_first h.symm]

lemma move_away (hi : i ≠ k) (hj : j ≠ k) :
    ⁅M.wheel f i j,M.wing f o A k⁆ = 0 := by
  by_cases e : i = o
  · subst i
    by_cases g : j = o
    · subst j;rw [wheel,Bracket.self,Bracket.zero_left]
    exact d.mixed g hi.symm hj
  by_cases g : j = o
  · subst j
    rw [wheel,Bracket.flip (M.P (f i)),Bracket.neg_left,d.mixed e hj.symm hi,neg_zero]
  by_cases a : k = o
  · subst k;rw [M.wing_origin,d.still e g]
  rw [M.wing_move _ _ a,Bracket.derive,d.split e g hi hj,d.still e g,
    Bracket.zero_left,Bracket.zero_right,add_zero]

theorem equivariant (i j k) :
    ⁅M.wheel f i j,M.wing f o A k⁆ = (if i = k then M.wing f o A j else 0) -
      (if j = k then M.wing f o A i else 0) := by
  by_cases h : i = j
  · subst j;rw [wheel,Bracket.self,Bracket.zero_left,sub_self]
  by_cases g : i = k
  · subst k;rw [d.move_first h,if_pos rfl,if_neg (Ne.symm h),sub_zero]
  by_cases e : j = k
  · subst k;rw [d.move_second h,if_neg h,if_pos rfl,zero_sub]
  rw [d.move_away g e,if_neg g,if_neg e,sub_self]

end RotationSeed

end SymmetricPair
end
end PolarHeat
