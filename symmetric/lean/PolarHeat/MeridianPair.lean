/-
Differentiate the square identity and use symmetry of the two mixed terms.
-/
import PolarHeat.EquatorCommutator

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

lemma mixed_symm (h : i ≠ o) (g : j ≠ o) :
    ⁅M.wheel f o i,M.wing f o A j⁆ = ⁅M.wheel f o j,M.wing f o A i⁆ := by
  rw [M.wing_move _ _ h,M.wing_move _ _ g,← sub_eq_zero,← Bracket.action,
    d.fork h.symm g.symm,d.still h g]

lemma square_b : ⁅M.wheel f o b,M.wing f o A b⁆ = -A := by
  rw [M.wing_move _ _ d.distinct.symm,d.meridian]

lemma mixed_b (h : i ≠ o) (g : i ≠ b) :
    ⁅M.wheel f o b,M.wing f o A i⁆ = 0 := by
  have e := congrArg (fun z : H →L[ℝ] H => ⁅M.wheel f b i,z⁆) d.square_b
  rw [Bracket.derive,d.chain g.symm d.distinct.symm h,d.send d.distinct.symm h g.symm,
    Bracket.neg_right,d.still d.distinct.symm h,neg_zero,d.mixed_symm h d.distinct.symm] at e
  apply smul_right_injective (H →L[ℝ] H) (two_ne_zero (α := ℝ))
  dsimp only
  rw [two_smul,smul_zero,e]

lemma mixed (h : i ≠ o) (g : j ≠ o) (e : i ≠ j) :
    ⁅M.wheel f o i,M.wing f o A j⁆ = 0 := by
  by_cases a : i = b
  · subst i;exact d.mixed_b g e.symm
  by_cases c : j = b
  · subst j;rw [d.mixed_symm h g,d.mixed_b h a]
  have m := congrArg (fun z : H →L[ℝ] H => ⁅M.wheel f b i,z⁆) (d.mixed_b g c)
  rw [Bracket.derive,d.chain (Ne.symm a) d.distinct.symm h,M.wing_move _ _ g,
    Bracket.derive (M.wheel f b i),d.still d.distinct.symm h,
    d.split d.distinct.symm h (Ne.symm c) e,Bracket.zero_left,Bracket.zero_right,add_zero,
    Bracket.zero_right,add_zero,Bracket.zero_right] at m
  rw [M.wing_move _ _ g,m]

end RotationSeed

end SymmetricPair
end
end PolarHeat
