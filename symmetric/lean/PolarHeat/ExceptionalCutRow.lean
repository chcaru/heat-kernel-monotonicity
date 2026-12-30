/-
A shortest simple weight crosses a touched root in the full exceptional form.
-/
import PolarHeat.ExceptionalCutDiagonal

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

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

omit [Fintype ι] in
theorem Diagram.cut_row (d : Diagram r a) (g : Restricted r m a R) (c : Certified T)
    (he : L = maximal T a) (hs : T.M T.first T.first < 2*T.δ)
    (hm : ∀ i, T.M T.first T.first ≤ T.M i i) :
    CutRow R L (lattice a) (r * (T.M T.first T.first:ℝ) / T.δ) r := by
  subst L
  have p := d.maximal_form c
  have h := d.toData c.checked c.orbits p
  obtain ⟨hg,hl,hu,hf⟩ := h.first_size c.checked hs hm
  have hw := h.min_weight p T.first hg hl hu hf (weight_mem T a T.first)
  obtain ⟨i,hi,ha⟩ := d.weight_touched g h.toFrame T.first
  have hh := h.gram T.first T.first
  rw [real_inner_self_eq_norm_sq] at hh
  refine ⟨?_,hl.trans_eq hh,_,i,hw,hi,hh,ha⟩
  rw [Deck.compact_of_full (d.full_span g),d.lattice_eq g]

end
end PolarHeat.Exceptional
