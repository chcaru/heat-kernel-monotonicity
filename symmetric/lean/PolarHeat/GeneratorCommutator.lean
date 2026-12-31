/-
The Lie bracket of transported generators is the curvature tensor of the frame.
-/
import PolarHeat.EquivariantGenerator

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

lemma origin_wing (h : i ≠ o) :
    M.wing f o A i = - ⁅M.P (f o),M.P (M.ad A (f i))⁆ := by
  rw [M.wing_move _ _ h,Bracket.flip _ A,M.ad_derive d.stabilizer,d.north,map_zero,
    Bracket.zero_left,zero_add]

lemma origin_bracket (h : i ≠ o) : ⁅A,M.wing f o A i⁆ = M.wheel f o i := by
  rw [d.origin_wing h,Bracket.neg_right,M.ad_derive d.stabilizer,d.north,d.square h,
    map_zero,Bracket.zero_left,zero_add,map_neg,Bracket.neg_right,neg_neg]

lemma wing_bracket (i j) :
    ⁅M.wing f o A i,M.wing f o A j⁆ = M.wheel f i j := by
  by_cases h : i = j
  · subst j;rw [Bracket.self,wheel,Bracket.self]
  by_cases g : i = o
  · subst i;rw [M.wing_origin,d.origin_bracket (Ne.symm h)]
  by_cases e : j = o
  · subst j
    rw [M.wing_origin,Bracket.flip _ A,d.origin_bracket g,wheel,wheel,Bracket.flip (M.P (f i))]
  have m := congrArg (fun z : H →L[ℝ] H => ⁅M.wheel f o i,z⁆) (d.origin_bracket e)
  rw [Bracket.derive,d.move_away (Ne.symm e) h,Bracket.zero_right,add_zero,
    d.fork (Ne.symm g) (Ne.symm e),← M.wing_move _ _ g] at m
  exact m

end RotationSeed

end SymmetricPair
end
end PolarHeat
