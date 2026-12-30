/-
Every elementary coordinate rotation is a product of geodesic translations.
-/
import PolarHeat.CoordinateGivens
import PolarHeat.GrassmannMatrixSystem

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (e : T ≃ₗ[ℝ] Tangent s)

lemma word_mixed (i : Fin 3) (p : Row s) (t : ℝ) :
    (system e).Word (givens (.inl i) (.inr p) t) := by
  have h := (system e).single (t • e.symm (single p i 1))
  rw [CartanMatrix.System.shift_smul,system_apply,e.apply_symm_apply,block_single] at h
  exact h

lemma word_mixed' (p : Row s) (i : Fin 3) (t : ℝ) :
    (system e).Word (givens (.inr p) (.inl i) t) := by
  rw [givens_swap]
  exact word_mixed e _ _ _

theorem word_turn {p q : Index s} (h : p ≠ q) (t : ℝ) :
    (system e).Word (givens p q t) := by
  rcases p with i|p <;> rcases q with j|q
  · exact givens_three (by simp) (by simp) h (word_mixed' e (.inl 0) i) (word_mixed' e _ j) t
  · exact word_mixed e i q t
  · exact word_mixed' e p j t
  exact givens_three (by simp) (by simp) h (word_mixed e 0 p) (word_mixed e 0 q) t

end ThreePlane
end
end PolarHeat
