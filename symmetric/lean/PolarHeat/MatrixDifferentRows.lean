/-
Two entries in distinct rows commute across different columns and rotate rows in the same column.
-/
import PolarHeat.MatrixRowPropagation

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

lemma bracket_rule (h : p ≠ q) (i j : Fin 3) : M.PairRule d.entry i j p q := by
  by_cases e : i = j
  · subst j
    refine d.propagate (p := .inl i) (q := .inr d.slot) ⟨by simp,fun _ => ?_,
      fun hn => (hn rfl).elim⟩ h
    change M.Turn d.entry _ _ ⁅M.P (d.core i i),M.P (f i d.slot)⁆
    rw [d.core_diag]
    exact d.mixed_turn i d.slot
  refine d.propagate (p := .inl i) (q := .inl j) ⟨by simpa using e,
    fun he => (e he).elim,fun _ => ?_⟩ h
  change ⁅M.P (d.core i i),M.P (d.core j j)⁆ = 0
  rw [d.core_diag,d.core_diag,Ring.lie_def,
    (d.flat.abelian _ (rescaled (X i)).property _ (rescaled (X j)).property).eq,sub_self]

end ShortBasis

end SymmetricPair
end
end PolarHeat
