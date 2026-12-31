/-
Extend the square identity to every direction by rotating the mixed terms.
-/
import PolarHeat.MeridianPair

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

lemma receive (h : i ≠ o) (g : j ≠ o) (e : i ≠ j) :
    ⁅M.wheel f i j,M.wing f o A j⁆ = - M.wing f o A i := by
  rw [wheel,Bracket.flip (M.P (f i)),Bracket.neg_left,d.send g h e.symm]

lemma square_all (h : i ≠ o) : ⁅M.wheel f o i,M.wing f o A i⁆ = - A := by
  by_cases g : i = b
  · subst i;exact d.square_b
  have e := congrArg (fun z : H →L[ℝ] H => ⁅M.wheel f b i,z⁆) (d.mixed_b h g)
  rw [Bracket.derive,d.chain (Ne.symm g) d.distinct.symm h,d.receive d.distinct.symm h
    (Ne.symm g),Bracket.neg_right,d.square_b,Bracket.zero_right,← sub_eq_add_neg] at e
  exact sub_eq_zero.mp e

lemma move_first (h : i ≠ j) : ⁅M.wheel f i j,M.wing f o A i⁆ = M.wing f o A j := by
  by_cases g : i = o
  · subst i;rw [M.wing_origin,M.wing_move _ _ h.symm]
  by_cases e : j = o
  · subst j
    rw [wheel,Bracket.flip (M.P (f i)),Bracket.neg_left,d.square_all h,neg_neg,M.wing_origin]
  exact d.send g e h

end RotationSeed

end SymmetricPair
end
end PolarHeat
