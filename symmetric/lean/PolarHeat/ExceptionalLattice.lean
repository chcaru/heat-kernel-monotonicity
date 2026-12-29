/-
Identify the exceptional coroot lattice and the centrality condition
using the metric diagram with simple coroots as input.
-/
import PolarHeat.ExceptionalDecision
import PolarHeat.RootLattices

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


namespace Diagram
variable (g : Diagram r a) (h : Restricted r m a R)
include g h

omit [Fintype ι] in
lemma on_simple {P : V → Prop} (hp : RootTest P) (hs : ∀ i, P (R i).a) (j) :
    P (rescale r (a j)) := by
  have hm : r • rescale r (a j) ∈ support a j := by
    rw [rescale,smul_inv_smul₀ g.pos.ne']
    exact ⟨_,.start,vertex_value a j⟩
  obtain ⟨i,hi|hi⟩ := (h.indices _).mpr ⟨_,hm⟩
  · exact hi.symm ▸ hs _
  rw [hi]
  exact (hp.symm _).mpr (hs _)

omit [Fintype ι] in
lemma lattice_eq : corootSpan R = lattice a := by
  apply le_antisymm
  · apply coroot_le.mpr
    intro i
    obtain ⟨j,hj⟩ := (h.indices _).mp ⟨i,.inl rfl⟩
    have he := dual_middle g.pos (g.size hj)
    rw [rescale,inv_smul_smul₀ g.pos.ne'] at he
    rw [he]
    obtain ⟨l,_,hl⟩ := hj
    exact hl ▸ combine_mem a l
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have ht := g.on_simple h (test_span _) (coroot_le.mp (le_refl (corootSpan R))) i
  simpa only [dual_middle g.pos (g.self i)] using! ht

omit [Fintype ι] in
theorem central (p : CentralForm R L) : Central r a L (lattice a) :=
  ⟨(g.lattice_eq h).symm.trans_le p.lower,
    fun i => Submodule.subset_span (Set.mem_range_self i),
    fun _ hz j => g.on_simple h (test_upper L) p.upper j _ hz⟩

end Diagram
end
end PolarHeat.Exceptional
