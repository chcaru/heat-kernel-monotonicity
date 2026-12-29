/-
An equivalence relation for root blocks, adjoining only the nonsplit pair identifications.
-/
import PolarHeat.PairRule

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

omit [Fintype ι]

def together (R : ι → Factor V) (L : Submodule ℤ V) (i j : ι) :=
  linked R i j ∨ Lock R L i j

def sector (R : ι → Factor V) (L : Submodule ℤ V) (i : ι) :=
  Submodule.span ℝ {v | ∃ j, together R L i j ∧ (R j).a = v}

lemma together.refl (R : ι → Factor V) (L : Submodule ℤ V) (i : ι) :
    together R L i i := Or.inl (linked.refl _ _)

lemma together.rev (h : together R L i j) : together R L j i :=
  h.imp linked.rev Lock.symm

lemma together.join (h : together R L i j) (p : Paired R L) (g : together R L j k) :
    together R L i k := by
  rcases h with h|h <;> rcases g with g|g
  · exact Or.inl (h.join g)
  · have he := (g.left.only h).mpr rfl
    subst i; exact Or.inr g
  · have he := (h.right.only g).mp rfl
    subst k; exact Or.inr h
  · have he := p.disjoint _ _ _ h.symm g
    subst k; exact together.refl _ _ _

lemma together.mem (h : together R L i j) : (R j).a ∈ sector R L i :=
  Submodule.subset_span ⟨_,h,rfl⟩

lemma together.same (h : together R L i j) (p : Paired R L) : sector R L i = sector R L j := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨a,ha,rfl⟩
    exact (h.rev.join p ha).mem
  rintro _ ⟨a,ha,rfl⟩
  exact (h.join p ha).mem

lemma sector_block (hn : ¬∃ j, Lock R L i j) : sector R L i = block R i := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨a,ha,rfl⟩
    exact (ha.resolve_right (fun h => hn ⟨a,h⟩)).mem
  rintro _ ⟨a,ha,rfl⟩
  exact (show together R L i a from Or.inl ha).mem

lemma sector_pair (p : Paired R L) (h : Lock R L i j) :
    sector R L i = block R i ⊔ block R j := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    rcases ha with ha|ha
    · exact Submodule.mem_sup_left ha.mem
    have he := p.disjoint _ _ _ h ha
    subst a
    exact Submodule.mem_sup_right (linked.refl _ _).mem
  apply sup_le <;> apply Submodule.span_le.mpr
  · rintro _ ⟨a,ha,rfl⟩
    exact (show together R L i a from Or.inl ha).mem
  rintro _ ⟨a,ha,rfl⟩
  exact ((show together R L i j from Or.inr h).join p (Or.inl ha)).mem
end
end PolarHeat.Deck
