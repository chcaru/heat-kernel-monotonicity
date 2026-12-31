/-
The two signs yield commuting infinitesimal translations. Each side also recovers the exterior square.
-/
import PolarHeat.SkewGenerators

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

lemma odd_pair (i j) : ⁅M.P (f i),M.wing f o A j⁆ = M.P (M.ad (M.wing f o A i) (f j)) := by
  rw [Bracket.flip,← M.P_ad (d.wing_mem _),d.alternating j i,map_neg,neg_neg]

theorem opposite (i j) :
    ⁅M.P (f i) + M.wing f o A i,M.P (f j) - M.wing f o A j⁆ = 0 := by
  rw [Bracket.add_left,Bracket.sub_right,Bracket.sub_right,d.wing_bracket,d.odd_pair,
    ← M.P_ad (d.wing_mem _),wheel]
  abel

lemma left_pair (i j) :
    ⁅M.P (f i) + M.wing f o A i,M.P (f j) + M.wing f o A j⁆ =
      (2:ℝ) • (M.P (M.ad (M.wing f o A i) (f j)) + M.wheel f i j) := by
  rw [Bracket.add_left,Bracket.add_right,Bracket.add_right,d.wing_bracket,d.odd_pair,
    ← M.P_ad (d.wing_mem _),two_smul,wheel]
  abel

lemma right_pair (i j) :
    ⁅M.P (f i) - M.wing f o A i,M.P (f j) - M.wing f o A j⁆ =
      (-2:ℝ) • (M.P (M.ad (M.wing f o A i) (f j)) - M.wheel f i j) := by
  rw [Bracket.sub_left,Bracket.sub_right,Bracket.sub_right,d.wing_bracket,d.odd_pair,
    ← M.P_ad (d.wing_mem _),neg_smul,two_smul,wheel]
  abel

end RotationSeed

end SymmetricPair
end
end PolarHeat
