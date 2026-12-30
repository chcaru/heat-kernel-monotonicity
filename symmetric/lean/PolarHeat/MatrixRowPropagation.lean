/-
Move a bracket computation from one ordered row pair to any other.
-/
import PolarHeat.DifferentRows
import PolarHeat.RealRowTurn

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

lemma change_second (a : M.PairRule d.entry i j p q) (h : p ≠ l) :
    M.PairRule d.entry i j p l := by
  by_cases e : q = l
  · rwa [← e]
  obtain ⟨A,b⟩ := d.row_turn e
  exact a.next b h

omit d [FiniteDimensional ℝ T] in
lemma third_row (p q : Fin 3 ⊕ Fin s) : ∃ t, t ≠ p ∧ t ≠ q := by
  let g := Sum.elim (id : Fin 3 → Fin 3) (fun _ : Fin s => (0 : Fin 3))
  obtain ⟨t,h,k⟩ := (by decide : ∀ i j : Fin 3, ∃ t, t ≠ i ∧ t ≠ j) (g p) (g q)
  exact ⟨.inl t,fun e => h (congrArg g e),fun e => k (congrArg g e)⟩

lemma propagate (a : M.PairRule d.entry i j p q) (h : l ≠ m) :
    M.PairRule d.entry i j l m := by
  obtain ⟨t,hp,hl⟩ := third_row p l
  have ha := d.change_second a hp.symm
  have hb := d.change_second ha.flip hl
  exact d.change_second hb.flip h

end ShortBasis

end SymmetricPair
end
end PolarHeat
