/-
In every excludable Cartan case the coroots span the entire flat.
-/
import PolarHeat.IrreducibleTable
import PolarHeat.CompactPeriods
import PolarHeat.TypeAVertices

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE

open Deck
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}

omit [Fintype ι] in
theorem Deck.coroots_curved (Q : ι → Factor V) :
    corootSpan Q ≤ (curved Q).restrictScalars ℤ :=
  coroot_le.mpr fun i => (curved Q).smul_mem _ (Submodule.subset_span (Set.mem_range_self i))

theorem Cartan.excluded_span {c : Cartan Q} (hs : Simple Q) (hn : ¬ c.Listed Λ) :
    curved Q = ⊤ := by
  have hc := coroots_curved Q
  cases c with
  | line | triangular | four => exact (hn trivial).elim
  | @a n r m e h =>
    rw [h.lattice hs] at hc
    apply top_unique
    rw [← h.spans]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    have he : (∑ j, (e i - e j)) ∈ curved Q :=
      (curved Q).sum_mem (fun j _ => hc (TypeA.coroot _ i j))
    rw [sum_sub_distrib,show ∑ j, e j = 0 from h.all,sub_zero,sum_const,card_univ,
      Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ] at he
    exact ((curved Q).smul_mem_iff h.size.ne').mp he
  | @signed n r s l m f h =>
    have h₁ := ((h.span_iff hs).mp hc).1
    apply top_unique
    rw [← h.spans]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    have he : (2:ℝ) • f i ∈ curved Q := by
      rw [two_smul]
      exact h₁ (Submodule.subset_span ⟨i,i,rfl⟩)
    exact ((curved Q).smul_mem_iff two_ne_zero).mp he
  | @exceptional n r m a t d g =>
    rw [d.lattice_eq g] at hc
    apply top_unique
    rw [← d.span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact hc (Submodule.subset_span (Set.mem_range_self i))
end
end PolarHeat
