/-
Every column undergoes the same elementary rotation from a short row to an axis row.
-/
import PolarHeat.DiagonalEntries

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

lemma spin_short (i j : Fin 3) (t p : Fin s) :
    M.spin (X i) (f i t) (f j p) = if t = p then -d.core i j else 0 := by
  by_cases e : i = j
  · subst j;rw [d.spin_own,d.core_diag]
  obtain ⟨u,v,l⟩ := d.align e
  have a := d.sum_projection l t p
  have b := d.difference_projection l t p
  have h := congrArg₂ (· + ·) a b
  rw [sub_add_add_cancel,← two_smul ℝ,← smul_add] at h
  apply smul_right_injective T (two_ne_zero (α := ℝ))
  dsimp only
  rw [h,d.core_split l]
  split
  · rw [one_smul];module
  rw [zero_smul,smul_zero]

end ShortBasis

end SymmetricPair
end
end PolarHeat
