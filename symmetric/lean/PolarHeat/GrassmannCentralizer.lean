/-
The full centralizer of the off-diagonal generators consists of the scalar matrices.
-/
import PolarHeat.PlaneCentralizer
import PolarHeat.GrassmannMatrixAxes

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

theorem block_centralizer (B : Full s) (h : ∀ p i, Commute B (horizontal p i)) :
    ∃ c : ℝ, B = c • (1 : Full s) := by
  let z : Row s := .inl 0
  have hd (p : Row s) (i : Fin 3) : B (.inr p) (.inr p) = B (.inl i) (.inl i) :=
    equal_diagonal (h p i) (by simp)
  have he (i : Index s) : B i i = B (.inr z) (.inr z) := by
    rcases i with i|p
    · exact (hd z i).symm
    exact (hd p 0).trans (hd z 0).symm
  refine ⟨B (.inr z) (.inr z),?_⟩
  ext a b
  rw [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  split
  next e => subst b;rw [mul_one,he a]
  next e =>
    rw [mul_zero]
    rcases b with i|p
    · obtain ⟨q,hq⟩ : ∃ q : Row s, a ≠ Sum.inr q := by
        by_cases g : a = .inr (.inl 0)
        · exact ⟨.inl 1,by simp [g]⟩
        exact ⟨.inl 0,g⟩
      have hc := (h q i).neg_right
      rw [horizontal,← turn_flip] at hc
      exact zero_off_plane hc (by simp) hq e
    obtain ⟨j,hj⟩ : ∃ j : Fin 3, a ≠ Sum.inl j := by
      by_cases g : a = .inl 0
      · exact ⟨1,by simp [g]⟩
      exact ⟨0,g⟩
    exact zero_off_plane (h p j) (by simp) hj e

end ThreePlane
end
end PolarHeat
