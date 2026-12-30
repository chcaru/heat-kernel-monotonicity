/-
The closed coroot cell follows from the label bound, also on the boundary.
-/
import PolarHeat.EdgeBisector
import PolarHeat.WeylCoroots

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {ξ w : V}

namespace Flips

variable [Fintype ι]

theorem closed_cell (p : CentralForm R L) (h : Weyl R) (hx : ∀ i, |⟪(R i).a,x⟫| ≤ 1) :
    InCell (corootSpan R) x := by
  rw [← both.span,(both.crystal p h).cell]
  have he (i : ι) : corootOf (R i).a = (2:ℝ) • axis R i := by
    rw [axis,corootOf,smul_smul,div_eq_mul_inv]
  have hb (i : ι) : |2 * ⟪x,corootOf (R i).a⟫| ≤ ‖corootOf (R i).a‖^2 := by
    rw [he,real_inner_smul_right,real_inner_comm,p.periods.dot,norm_smul,
      Real.norm_of_nonneg two_pos.le,mul_pow,abs_mul,abs_mul,abs_mul,abs_of_pos two_pos,
      abs_of_nonneg (sq_nonneg _)]
    linarith [mul_le_mul_of_nonneg_left (hx i) (sq_nonneg ‖axis R i‖)]
  rintro _ ⟨i,rfl|rfl⟩
  · exact (abs_le.mp (hb i)).2
  rw [inner_neg_right,norm_neg]
  linarith [(abs_le.mp (hb i)).1]

theorem Edge.in_cell (a : Edge R L i j) (p : CentralForm R L) (h : Weyl R) :
    InCell (corootSpan R) (axis R i + axis R j) := by
  apply closed_cell p h
  intro k
  rcases a.labels p.periods k with e|e|e <;> simp [e]

end Flips
end
end PolarHeat.Deck
