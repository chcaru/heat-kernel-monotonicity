/-
Attainment and the full minimizing Weyl orbit at maximal periods.
-/
import PolarHeat.ExceptionalDominance

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

namespace Diagram
variable (g : Diagram r a) (h : Restricted r m a R)
include g h

variable [Finite (group R)]

theorem root_minimum (t : ESeries n) (p : CentralForm R (maximal t.table a))
    (w : Weyl R) (hx : integerOn (maximal t.table a) x) (hn : x ≠ 0)
    (he : energy R x ≤ energy R (axisVec r a t.table.θ)) :
    x ∈ orbit R (axisVec r a t.table.θ) := by
  obtain ⟨v,hv,hd⟩ := g.representative h t.certified x
  have b := g.setup h t
  rw [← b.root_weight (Table.prices t)] at he ⊢
  have e := b.dominant_full (Table.prices t) (Table.residues t)
    (orbit_integral p hx hv) (nonzero hn hv) hd ((orbit_energy w hv).trans_le he)
  exact e ▸ orbit_rev hv

theorem root_attained (t : ESeries n) (p : CentralForm R (maximal t.table a))
    (w : Weyl R) : Attained (maximal t.table a) R (energy R (axisVec r a t.table.θ)) := by
  have b := g.setup h t
  refine ⟨fun v hv hn => le_of_not_gt fun hl =>
    hl.ne (orbit_energy w (g.root_minimum h t p w hv hn hl.le)),axisVec r a t.table.θ,?_,?_,rfl⟩
  · rw [← b.root_weight (Table.prices t)]
    exact (g.allowed_iff t.certified (Table.residues t)).mpr (Table.admitted (Table.prices t))
  rw [← b.root_weight (Table.prices t)]
  exact b.base.dual_nonzero _

end Diagram

end
end PolarHeat.Exceptional
