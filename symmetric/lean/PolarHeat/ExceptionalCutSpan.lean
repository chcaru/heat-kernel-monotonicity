/-
The exceptional flat is curved and the first simple root crosses the weight.
-/
import PolarHeat.ExcludedSpan
import PolarHeat.ExceptionalLattice
import PolarHeat.CentralCutLength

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


open Deck

omit [Fintype ι] in
lemma Diagram.full_span (d : Diagram r a) (g : Restricted r m a R) :
    curved R = ⊤ := by
  have hc := coroots_curved R
  rw [d.lattice_eq g] at hc
  apply top_unique
  rw [← d.span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact hc (Submodule.subset_span (Set.mem_range_self i))

omit [Fintype ι] in
lemma Diagram.weight_touched (d : Diagram r a) (g : Restricted r m a R)
    (h : Frame r a w) (i : Fin n) :
    ∃ j, touched R (w i) j ∧ 2*‖Deck.part R (w i) j‖^2 = r := by
  have hw := d.on_simple g (witness_test R) (all_witness R) i
  apply rootWitness.middle d.pos hw (d.self i)
  rw [h.value,h.dual,if_pos rfl,mul_one]

end
end PolarHeat.Exceptional
