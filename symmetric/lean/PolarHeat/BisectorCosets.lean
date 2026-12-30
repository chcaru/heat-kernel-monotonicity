/-
Separation of the two active sheets on any simple bisector. No hypothesis of shortest length outside a subgroup.
-/
import PolarHeat.CosetSystem

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

namespace Bisector
variable {K : ℝ → V → ℝ} {S : ℝ → ℝ}
    (h : ∀ y, Nearest L (mid z) y ↔ y = 0 ∨ y = z)
include h

lemma one (hq : Q ≤ L) (hn : z ∉ Q) (hc : Nearest L (mid z) c) :
    InCell Q (mid z-c) ∧ Single Q (mid z-c) := by
  refine single_at_nearest hc hq ?_
  intro y hy he
  rcases (h _).mp hc with rfl|rfl <;> rcases (h _).mp hy with rfl|rfl
  · rfl
  · exact (hn (by simpa using he)).elim
  · exact (hn (by simpa using Q.neg_mem he)).elim
  rfl

lemma gap [FiniteDimensional ℝ V] [DiscreteTopology Q] (p : Transversal L Q W)
    {i j k : τ} (hi : 0 - W i ∈ Q) (hj : z - W j ∈ Q) (hki : k ≠ i) (hkj : k ≠ j) :
    ‖mid z‖ ^ 2 / 2 < cost Q (W k) (mid z) := by
  have hx : InCell L (mid z) := (h _).mpr (Or.inl rfl)
  refine lt_of_le_of_ne (cost_lower p.sub (p.periods k) hx) ?_
  intro he
  obtain ⟨v,hv⟩ := exists_nearest Q (mid z - W k)
  rcases (h _).mp (sheet_near p.sub (p.periods k) hx he.symm hv) with e|e
  · exact hki (p.only (by rw [← e,add_sub_cancel_left]; exact hv.1) hi)
  exact hkj (p.only (by rw [← e,add_sub_cancel_left]; exact hv.1) hj)

end Bisector
end
end PolarHeat
