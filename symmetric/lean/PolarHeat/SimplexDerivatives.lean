/-
All partial derivatives and ordered-pair inequalities in the original orthonormal coordinates.
-/
import PolarHeat.SimplexComparison

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

variable {k : ℕ} {f : Fin (k+1) → V}

namespace Ordered

variable {c : Coordinates k V} {G : ℝ → V → ℝ}

/-- Every partial derivative, and also the comparison between any two points
whose coordinates all increase. Both statements include all boundary faces. -/
def Nonincreasing (c : Coordinates k V) (G : ℝ → V → ℝ) :=
  ∀ t, 0 < t →
    (∀ x, c.simplex x → ∀ i, fderiv ℝ (G t) x (c.axis i) ≤ 0) ∧
    (∀ x, c.simplex x → ∀ y, c.simplex y →
      (∀ i, ⟪c.axis i,x⟫ ≤ ⟪c.axis i,y⟫) → G t y ≤ G t x)

theorem normalized_order (h : Compared c.axes G) : Nonincreasing c G := by
  intro t ht
  obtain ⟨hd,he⟩ := h _ ht
  constructor
  · intro x hx i
    apply hd x ((c.simplex_iff _).mp hx)
    refine ⟨by rw [c.span]; trivial,fun j => ?_⟩
    rw [Coordinates.axes,real_inner_smul_left]
    refine mul_nonneg (c.side_pos _).le ?_
    by_cases hij : j = i
    · rw [hij,real_inner_self_eq_norm_sq]; exact sq_nonneg _
    rw [c.basis.inner_eq_zero hij]
  intro x hx y hy hxy
  apply he x ((c.simplex_iff _).mp hx) y ((c.simplex_iff _).mp hy)
  intro i
  simp only [Coordinates.axes,real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (hxy _) (c.side_pos i).le

end Ordered

end
end PolarHeat.Harmonic
