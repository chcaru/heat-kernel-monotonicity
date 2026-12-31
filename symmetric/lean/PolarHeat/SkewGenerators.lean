/-
The mixed tangent action is alternating. All identities follow from the action at one direction.
-/
import PolarHeat.GeneratorCommutator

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

lemma origin_skew (h : i ≠ o) : M.ad (M.wing f o A i) (f o) = -M.ad A (f i) := by
  rw [M.wing_move _ _ h,M.ad_bracket (M.bracket_mem ..) d.stabilizer,d.north,
    map_zero,d.fst h.symm,zero_sub]

lemma move_tangent (i j k l) :
    M.ad (M.wheel f i j) (M.ad (M.wing f o A k) (f l)) =
      M.ad ⁅M.wheel f i j,M.wing f o A k⁆ (f l) +
        M.ad (M.wing f o A k) (M.ad (M.wheel f i j) (f l)) := by
  rw [M.ad_bracket (M.bracket_mem ..) (d.wing_mem k),sub_add_cancel]

lemma ad_move (h : i ≠ o) (j) :
    M.ad (M.wheel f o i) (M.ad A (f j)) =
      M.ad (M.wing f o A i) (f j) + M.ad A (M.ad (M.wheel f o i) (f j)) := by
  rw [M.wing_move _ _ h,M.ad_bracket (M.bracket_mem ..) d.stabilizer,sub_add_cancel]

lemma alternating (i j) : M.ad (M.wing f o A i) (f j) = -M.ad (M.wing f o A j) (f i) := by
  by_cases e : i = o
  · subst i
    by_cases h : j = o
    · subst j;rw [M.wing_origin,d.north,neg_zero]
    rw [M.wing_origin,d.origin_skew h,neg_neg]
  by_cases g : j = o
  · subst j;rw [M.wing_origin,d.origin_skew e]
  have p := congrArg (M.ad (M.wheel f o i)) (d.origin_skew g)
  rw [d.move_tangent,map_neg,d.ad_move e,d.fst (Ne.symm e)] at p
  by_cases h : i = j
  · subst j
    rw [d.snd (Ne.symm e),map_neg,d.north,neg_zero,add_zero,d.square_all e,
      M.ad_neg,d.north,neg_zero,zero_add] at p
    exact p
  rw [d.away (Ne.symm g) h,map_zero,add_zero,d.move_away (Ne.symm g) h,M.ad_zero,
    zero_add] at p
  rw [p,neg_neg]

end RotationSeed

end SymmetricPair
end
end PolarHeat
