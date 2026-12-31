/-
The generator commutes with the whole equatorial rotation algebra.
-/
import PolarHeat.TransportedGenerator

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

lemma wing_mem (i) : M.wing f o A i ∈ M.k := by
  unfold wing;split
  · exact d.stabilizer
  exact M.k_bracket (M.bracket_mem ..) d.stabilizer

lemma still (h : i ≠ o) (g : j ≠ o) : ⁅M.wheel f i j,A⁆ = 0 := by
  by_cases e : i = b
  · subst i
    by_cases p : j = b
    · subst j;rw [wheel,Bracket.self,Bracket.zero_left]
    exact d.equator g p
  by_cases p : j = b
  · subst j;rw [wheel,Bracket.flip (M.P (f i)),Bracket.neg_left,d.equator h e,neg_zero]
  rw [← d.fork (Ne.symm e) (Ne.symm p),Bracket.action,d.equator h e,d.equator g p,
    Bracket.zero_right,Bracket.zero_right,sub_zero]

lemma send (h : i ≠ o) (g : j ≠ o) (e : i ≠ j) :
    ⁅M.wheel f i j,M.wing f o A i⁆ = M.wing f o A j := by
  rw [M.wing_move _ _ h,M.wing_move _ _ g,Bracket.derive,d.still h g,
    d.chain e h g,Bracket.zero_right,add_zero]

end RotationSeed

end SymmetricPair
end
end PolarHeat
