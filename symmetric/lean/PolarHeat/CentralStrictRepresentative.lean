/-
At a point with strict strip inequalities all closest representatives of each central class are minimal modulo the coroot lattice.
-/
import PolarHeat.LabelCell
import PolarHeat.CellInterior
import PolarHeat.Ray

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE Deck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L H : Submodule ℤ V}
    {z ξ a : V} {i : ι} {Z B : ℝ}

variable {x y : V}

omit [Fintype ι] in
lemma CentralForm.coroot_only (p : CentralForm R L) :
    CentralForm R (corootSpan R) :=
  ⟨p.toSimple,p.nonzero,le_rfl,fun i _ hz => p.upper i _ (p.lower hz)⟩

theorem CentralForm.strict_rep (p : CentralForm R L) (w : Weyl R)
    (hx : ∀ i, |⟪(R i).a,x⟫| < 1) (hz : z ∈ L)
    (hn : Nearest (corootSpan R) (x-z) y) :
    InCell (corootSpan R) (z+y) := by
  apply Flips.closed_cell p w
  intro i
  obtain ⟨k,hk⟩ := p.upper i _ (L.add_mem hz (p.lower hn.1))
  have hb := p.coroot_only.strip_bound hn.translate i
  rw [sub_sub,inner_sub_right,hk,abs_le] at hb
  obtain ⟨hl,hu⟩ := abs_lt.mp (hx i)
  have ha : (-2:ℝ) < k := by linarith
  have hc : (k:ℝ) < 2 := by linarith
  have : -2 < k := by exact_mod_cast ha
  have : k < 2 := by exact_mod_cast hc
  rw [hk,abs_le]
  exact_mod_cast (show -1 ≤ k ∧ k ≤ 1 by omega)
end
end PolarHeat
