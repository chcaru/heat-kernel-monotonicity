/-
The desired bracket of entries in two different rows and its transpose.
-/
import PolarHeat.CoordinateCommutator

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

variable {ι κ : Type} {D : ι → κ → T} {p q l r : ι}

structure PairRule (D : ι → κ → T) (i j : κ) (p q : ι) : Prop where
  ne : p ≠ q
  same : i = j → M.Turn D p q ⁅M.P (D p i),M.P (D q j)⁆
  diff : i ≠ j → ⁅M.P (D p i),M.P (D q j)⁆ = 0

variable {M} {i j : κ}

lemma PairRule.flip (a : M.PairRule D i j p q) : M.PairRule D j i q p := by
  have he : ⁅M.P (D q j),M.P (D p i)⁆ = -⁅M.P (D p i),M.P (D q j)⁆ := by
    rw [Ring.lie_def,Ring.lie_def,neg_sub]
  refine ⟨a.ne.symm,fun h => ?_,fun h => ?_⟩
  · rw [he];exact (a.same h.symm).reverse
  rw [he,a.diff h.symm,neg_zero]

lemma PairRule.next (a : M.PairRule D i j p q) (b : M.Turn D q r A) (h : p ≠ r) :
    M.PairRule D i j p r := by
  have he := M.ad_derive b.mem (D p i) (D q j)
  rw [b.other a.ne h,b.from_left,map_zero,Bracket.zero_left,zero_add] at he
  refine ⟨h,fun g => ?_,fun g => ?_⟩
  · rw [← he];exact (a.same g).chain b h
  rw [← he,a.diff g,Bracket.zero_right]

end SymmetricPair
end
end PolarHeat
