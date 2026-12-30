/-
An elementary column bracket rotates those columns in all rows.
-/
import PolarHeat.MatrixSameRow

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

theorem columns (p q : Fin 3 ⊕ Fin s) (i j k : Fin 3) :
    M.ad ⁅M.P (d.entry p i),M.P (d.entry p j)⁆ (d.entry q k) =
      (if i = k then d.entry q j else 0) - (if j = k then d.entry q i else 0) := by
  obtain ⟨l,hl,_⟩ := third_row q q
  rw [d.switch_row p l,M.tangent_bianchi,d.across hl,d.across hl]

theorem column_turn (p : Fin 3 ⊕ Fin s) (h : i ≠ j) :
    M.Turn (fun k l => d.entry l k) i j ⁅M.P (d.entry p i),M.P (d.entry p j)⁆ := by
  refine ⟨h,M.bracket_mem ..,fun l => ?_,fun l => ?_,fun {k} a b l => ?_⟩
  · rw [d.columns,if_pos rfl,if_neg h.symm,sub_zero]
  · rw [d.columns,if_pos rfl,if_neg h,zero_sub]
  rw [d.columns,if_neg a.symm,if_neg b.symm,sub_zero]

end ShortBasis

end SymmetricPair
end
end PolarHeat
