/-
All signed roots are obtained from a single simple root. Establish crystallographicity by conjugating the reflection along each path.
-/
import PolarHeat.CartanMove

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


def support (a : Fin n → V) (o : Fin n) : Set V :=
  {x | ∃ l : Row n, Reach (vertex o) l ∧ combine a l = x}

lemma root_member (h : Orbits T) (i : Fin n) :
    vertex i ∈ full T.roots := mem_full.mpr (.inl (h.simple i))

lemma Orbits.from_simple (h : Orbits T) (o : Fin n) (l : Row n) :
    l ∈ full T.roots ↔ Reach (vertex o) l :=
  let hr := (h.roots.iff _).mp (root_member h o)
  (h.roots.iff l).trans ⟨fun hx => hr.symm.trans hx,fun hx => hr.trans hx⟩

lemma Orbits.support_eq (h : Orbits T) (a : Fin n → V) (o : Fin n) :
    support a o = signed a T.roots := by
  ext x
  constructor
  · rintro ⟨l,hl,rfl⟩
    rcases mem_full.mp ((h.from_simple o _).mpr hl) with hx | hx
    · exact ⟨l,hx,.inl rfl⟩
    exact ⟨-l,hx,.inr (by rw [combine_neg,neg_neg])⟩
  rintro ⟨l,hl,rfl|rfl⟩
  · exact ⟨l,(h.from_simple o _).mp (mem_full.mpr (.inl hl)),rfl⟩
  exact ⟨-l,(h.from_simple o _).mp (mem_full.mpr (.inr (by simpa))),combine_neg ..⟩

lemma Orbits.lattice_eq (h : Orbits T) (a : Fin n → V) :
    lattice a = Submodule.span ℤ (signed a T.roots) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨vertex i,h.simple i,.inl (vertex_value _ _).symm⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨l,_,rfl|rfl⟩
  · exact combine_mem a l
  exact (lattice a).neg_mem (combine_mem a l)

namespace Diagram

variable (h : Diagram r a) {o : Fin n}
include h

lemma stable (i) (hx : x ∈ support a o) : reflection r (a i) x ∈ support a o := by
  obtain ⟨l,hl,rfl⟩ := hx
  exact ⟨_,hl.step i,(h.reflect l i).symm⟩

lemma size (hx : x ∈ support a o) : ‖x‖^2 = 2*r := by
  obtain ⟨l,hl,rfl⟩ := hx
  induction hl with
  | start => rw [vertex_value,h.self]
  | step _ i ih =>
    rw [← h.reflect,← real_inner_self_eq_norm_sq,reflection_inner h.pos (h.self i),
      real_inner_self_eq_norm_sq,ih]

lemma reflection_closed (hx : x ∈ support a o) :
    ∀ y ∈ support a o, ∃ k : ℤ, ⟪x,y⟫ = (k:ℝ)*r ∧ y-(k:ℝ) • x ∈ support a o := by
  obtain ⟨l,hl,rfl⟩ := hx
  induction hl with
  | start =>
    rintro _ ⟨l,hl,rfl⟩
    rw [vertex_value]
    exact ⟨dynkin l o,by rw [h.evaluation,mul_comm],_,hl.step o,move_combine ..⟩
  | @step u _ i ih =>
    intro y hy
    obtain ⟨k,hk,hr⟩ := ih _ (h.stable i hy)
    have hi := h.stable i hr
    rw [reflection_linear,reflection_self h.pos (h.self i),h.reflect] at hi
    refine ⟨k,?_,hi⟩
    rw [← h.reflect,← hk,← reflection_inner h.pos (h.self i) (combine a u)
      (reflection r (a i) y),reflection_self h.pos (h.self i)]


lemma roots (ho : Orbits T) : Roots r a T.roots (lattice a) := by
  have he := ho.support_eq a T.e.i
  have hs (x) (hx : x ∈ signed a T.roots) : ‖x‖^2 = 2*r := h.size (he.symm ▸ hx)
  refine ⟨⟨?_,?_,?_⟩,fun l hl => hs _ ⟨l,hl,.inl rfl⟩,ho.lattice_eq a⟩
  · rintro _ hx rfl
    have hz := hs _ hx
    rw [norm_zero] at hz
    nlinarith [h.pos]
  · rintro _ ⟨l,hl,rfl|rfl⟩
    · exact ⟨_,hl,.inr rfl⟩
    exact ⟨_,hl,.inl (neg_neg _)⟩
  intro x hx y hy
  rw [← he] at hx hy ⊢
  obtain ⟨k,hk,hk'⟩ := h.reflection_closed hx y hy
  exact ⟨k,by rw [h.size hx,hk];ring,hk'⟩

theorem toData (ht : T.Checked) (ho : Orbits T) (p : Central r a L (lattice a)) :
    T.Data r a (weights T a) L (lattice a) :=
  ⟨h.frame ht ho,p,h.roots ho,h.gram_dual ht ho⟩

end Diagram
end
end PolarHeat.Exceptional
