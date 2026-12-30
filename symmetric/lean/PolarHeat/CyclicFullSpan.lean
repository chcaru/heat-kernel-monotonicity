/-
The differences span the type A flat.
-/
import PolarHeat.CyclicShortestVertex
import PolarHeat.ExcludedSpan

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Deck

lemma Family.full_span (h : Family r m e R) (hs : Simple R) : curved R = ⊤ := by
  have hc := coroots_curved R
  rw [h.lattice hs] at hc
  apply top_unique
  rw [← h.spans]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have he : (∑ j, (e i - e j)) ∈ curved R :=
    (curved R).sum_mem (fun j _ => hc (coroot _ i j))
  rw [sum_sub_distrib,show ∑ j, e j = 0 from h.all,sub_zero,sum_const,card_univ,
    Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ] at he
  exact ((curved R).smul_mem_iff h.size.ne').mp he

end
end PolarHeat.TypeA
