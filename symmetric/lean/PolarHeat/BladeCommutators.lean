/-
Jacobi extends commutation from the initial six directions to all pairs of frame elements.
-/
import PolarHeat.BladeBasis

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

namespace RotationSeed
variable {M} {f : Fin 6 → T} {o b i j k l : Fin 6} (d : M.RotationSeed f o b A)
include d

lemma opposite_first (i : Fin 6) (p : Slot) :
    ⁅M.P (f i) + M.wing f o A i,M.P (d.vector p) - d.generator p⁆ = 0 := by
  rcases p with j|⟨⟨k,l⟩,_⟩
  · exact d.opposite i j
  change ⁅_,M.P (M.blade f o A k l) - M.wheel f k l⁆ = 0
  apply smul_right_injective (H →L[ℝ] H) (neg_ne_zero.mpr (two_ne_zero (α := ℝ)))
  dsimp only
  rw [← Bracket.smul_right,blade,← d.right_pair,Bracket.derive,d.opposite,d.opposite,
    Bracket.zero_left,Bracket.zero_right,add_zero,smul_zero]

theorem opposite_basis (p q : Slot) :
    ⁅M.P (d.vector p) + d.generator p,M.P (d.vector q) - d.generator q⁆ = 0 := by
  rcases p with i|⟨⟨k,l⟩,_⟩
  · exact d.opposite_first i q
  change ⁅M.P (M.blade f o A k l) + M.wheel f k l,_⁆ = 0
  apply smul_right_injective (H →L[ℝ] H) (two_ne_zero (α := ℝ))
  dsimp only
  rw [← Bracket.smul_left,blade,← d.left_pair,Bracket.action,
    d.opposite_first,d.opposite_first,Bracket.zero_right,Bracket.zero_right,sub_zero,smul_zero]

end RotationSeed

end SymmetricPair
end
end PolarHeat
