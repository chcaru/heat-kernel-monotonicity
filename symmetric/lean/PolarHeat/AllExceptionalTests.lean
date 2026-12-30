/-
Apply the five explicit tests without an assumption on the global form.
-/
import PolarHeat.ExceptionalEdgeRise
import PolarHeat.FiniteWeyl
import PolarHeat.ExceptionalLattice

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

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
    [DiscreteTopology L] [IsZLattice ℝ L]

theorem test_all (t : ESeries n) (law : Law L R D) : NormalRise L D.profile := by
  haveI := group.finite law.form
  have hu := g.forms t.certified (Table.residues t) (g.central h law.form)
  rcases hu with b|b
  · subst L; exact g.edge_rise h t law
  cases t
  · subst L; exact g.ray_rise h .six law Ray.valid6 Ray.value6.2
  · subst L; exact g.ray_rise h .seven law Ray.valid7 Ray.value7.2
  rw [g.only .eight rfl] at b
  subst L
  exact g.edge_rise h .eight law

end Diagram

end
end PolarHeat.Exceptional
