/-
Apply the exact edge derivative to all three simply connected E forms.
-/
import PolarHeat.ExceptionalFullRise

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

theorem edge_rise [DiscreteTopology (lattice a)] [IsZLattice ℝ (lattice a)]
    (t : ESeries n) (law : Law (lattice a) R D) : NormalRise (lattice a) D.profile := by
  have u := g.base_term h t law
  have hp := (g.toData t.certified.checked t.certified.orbits g.base_central).foot
    t.certified.checked
  have b := g.setup h t
  apply law.first_rise (b.attained (g.motion h law.form law.weyl)).lower hp
  obtain ⟨c,hc,hd⟩ := heat_slope u (t.table.e.point (weights t.table a))
    (chord t.table (weights t.table a))
  rw [g.edge_value h t,t.certified.checked.chord_eq,map_smul,smul_eq_mul] at hd
  intro hz
  rw [hz,mul_zero] at hd
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity) : -(2*π) ≠ (0:ℝ)) (edgeValue_ne t.certified))
    hc.ne') hd.symm

omit [Fintype ι] [Finite (group R)] [FiniteDimensional ℝ V] h in
theorem only (t : ESeries n) (hd : t.table.δ = 1) : maximal t.table a = lattice a := by
  refine le_antisymm (fun x hx => ?_) (g.maximal_form t.certified).sub
  obtain ⟨k,hl,hu,hk⟩ := reduced t.certified.checked (Table.residues t) hx
  simpa only [show k=0 by omega,zero_smul,sub_zero] using hk

end Diagram

end
end PolarHeat.Exceptional
