/-
Column brackets do not depend on the row used to generate them.
-/
import PolarHeat.MatrixDifferentRows
import PolarHeat.TangentBianchi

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

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

namespace ShortBasis
variable {M} {f : Fin 3 → Fin s → T} (d : M.ShortBasis X r s f)
include d

variable [FiniteDimensional ℝ T]

variable {p q l m : Fin 3 ⊕ Fin s}

lemma switch_row (p q : Fin 3 ⊕ Fin s) (i j : Fin 3) :
    ⁅M.P (d.entry p i),M.P (d.entry p j)⁆ = ⁅M.P (d.entry q i),M.P (d.entry q j)⁆ := by
  by_cases h : p = q
  · rw [h]
  by_cases g : i = j
  · rw [g,Ring.lie_def,Ring.lie_def,sub_self,sub_self]
  obtain ⟨A,a⟩ := d.row_turn h
  have he := M.ad_derive a.mem (d.entry p i) (d.entry q j)
  rw [(d.bracket_rule h i j).diff g,Bracket.zero_right,a.from_left,a.from_right,map_neg,
    Bracket.neg_right,← sub_eq_add_neg] at he
  exact (sub_eq_zero.mp he.symm).symm

lemma across (h : p ≠ q) (i j k : Fin 3) :
    M.ad ⁅M.P (d.entry p i),M.P (d.entry q j)⁆ (d.entry p k) =
      if i = j then d.entry q k else 0 := by
  split
  next e => exact ((d.bracket_rule h i j).same e).from_left k
  next e => rw [(d.bracket_rule h i j).diff e,M.ad_zero]

end ShortBasis

end SymmetricPair
end
end PolarHeat
