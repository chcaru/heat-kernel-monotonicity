/-
The first nonconstant heat layers for both global forms in all three E series.
-/
import PolarHeat.ExceptionalFirstLayer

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

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}

theorem base_term [DiscreteTopology (lattice a)] [IsZLattice ℝ (lattice a)]
    (t : ESeries n) (law : Law (lattice a) R D) :
    TypeA.Leading D (least t.table r a R) (realSum R (fundamental t.table r a t.table.first)) := by
  have b := g.setup h t
  exact leading law (b.attained (g.motion h law.form law.weyl))
    (b.base.dual_nonzero _) (fun _ => g.minimizers h t law.form law.weyl)

theorem full_term (t : ESeries n) [DiscreteTopology (maximal t.table a)]
    [IsZLattice ℝ (maximal t.table a)] (law : Law (maximal t.table a) R D) :
    TypeA.Leading D (energy R (axisVec r a t.table.θ)) (realSum R (axisVec r a t.table.θ)) := by
  have hn : axisVec r a t.table.θ ≠ 0 := by
    have b := g.setup h t
    rw [← b.root_weight (Table.prices t)]
    exact b.base.dual_nonzero _
  exact leading law (g.root_attained h t law.form law.weyl) hn
    (fun _ hx ne hl => Or.inl (g.root_minimum h t law.form law.weyl hx ne hl))

end Diagram

end
end PolarHeat.Exceptional
