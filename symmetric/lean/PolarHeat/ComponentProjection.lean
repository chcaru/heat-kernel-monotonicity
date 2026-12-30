/-
The coordinate projection is either zero or the identity on a signed axis.
-/
import PolarHeat.ComponentParity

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

def project (R : ι → Factor V) (L : Submodule ℤ V) (i : ι) (x : V) :=
  ∑ j ∈ component R L i, part R x j

lemma project_add (R : ι → Factor V) (L : Submodule ℤ V) (i : ι) (x y : V) :
    project R L i (x+y) = project R L i x + project R L i y := by
  simp only [project,part_add,sum_add_distrib]

open scoped Classical in
lemma project_axis (p : Periods R L Q) (hj : isolated R j) (hx : x = axis R j ∨ x = -axis R j)
    (i : ι) : project R L i x = if j ∈ component R L i then x else 0 := by
  classical
  have ht (k : ι) (hk : k ≠ j) : part R x k = 0 := by
    rcases hx with rfl|rfl <;> simp [part,axis_orth hj hk]
  split_ifs with e
  · rw [project,sum_eq_single_of_mem j e (fun k _ hk => ht k hk)]
    rcases hx with rfl|rfl <;> simp [part,p.eval]
  exact sum_eq_zero (fun k hk => ht k (fun h => e (h ▸ hk)))

end Flips
end
end PolarHeat.Deck
