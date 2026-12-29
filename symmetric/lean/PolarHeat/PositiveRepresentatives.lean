/-
Allow an arbitrary choice of signs and enumeration for the positive restricted roots. No root projection counts enter the input.
-/
import PolarHeat.CartanRoots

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


def axisVec (r : ℝ) (a : Fin n → V) (l : Row n) := rescale r (combine a l)

def represents (r : ℝ) (a : Fin n → V) (x : V) (l : Row n) :=
  x = axisVec r a l ∨ x = -axisVec r a l

/-- The root family consists of one sign of each element of the
simple-reflection orbits of the simple roots. -/
structure Restricted (r m : ℝ) (a : Fin n → V) (R : ι → Factor V) : Prop where
  simple : Simple R
  positive : 0 < m
  constant : ∀ j, (R j).m = m
  indices : ∀ x,
    (∃ j, x = (R j).a ∨ x = -(R j).a) ↔ ∃ i, r • x ∈ support a i

lemma Frame.injective (h : Frame r a w) : Function.Injective (axisVec r a) := by
  intro l u he
  funext i
  have hh := congrArg (fun x => ⟪x,w i⟫) he
  simp only [axisVec,rescale,real_inner_smul_left,h.combination,← mul_assoc] at hh
  have hr := h.pos
  field_simp at hh
  exact_mod_cast hh

lemma Orbits.unique_sign (ho : Orbits T) (hl : l ∈ T.roots) (hu : u ∈ T.roots) :
    l ≠ -u := by
  have hh := (List.nodup_append.mp ho.roots.once).2.2
  exact Ne.symm (hh _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨_,hu,rfl⟩)) _ hl)

lemma Frame.unique (h : Frame r a w) (ho : Orbits T)
    (hl : l ∈ T.roots) (hu : u ∈ T.roots)
    (hx : represents r a x l) (hy : represents r a x u) : l = u := by
  have hn : axisVec r a l ≠ -axisVec r a u := by
    rw [show -axisVec r a u = axisVec r a (-u) by
      simp only [axisVec,rescale,combine_neg,smul_neg]]
    exact fun he => ho.unique_sign hl hu (h.injective he)
  apply h.injective
  rcases hx with rfl|rfl <;> rcases hy with he|he
  · exact he
  · exact (hn he).elim
  · exact (hn (neg_eq_iff_eq_neg.mp he)).elim
  · exact neg_inj.mp he

omit [Fintype ι] in
lemma Restricted.left (h : Restricted r m a R) (ho : Orbits T) (hr : 0 < r)
    (i) : ∃ l ∈ T.roots, represents r a (R i).a l := by
  obtain ⟨j,hj⟩ := (h.indices _).mp ⟨i,.inl rfl⟩
  rw [ho.support_eq] at hj
  obtain ⟨l,hl,he|he⟩ := hj
  · exact ⟨l,hl,.inl (by rw [axisVec,rescale,← he,inv_smul_smul₀ hr.ne'])⟩
  refine ⟨l,hl,.inr ?_⟩
  rw [axisVec,rescale,← smul_neg,← he,inv_smul_smul₀ hr.ne']

omit [Fintype ι] in
lemma Restricted.right (h : Restricted r m a R) (ho : Orbits T)
    (hr : 0 < r) (hl : l ∈ T.roots) :
    ∃ i, represents r a (R i).a l := by
  have hv : r • axisVec r a l ∈ support a T.e.i := by
    rw [axisVec,rescale,smul_inv_smul₀ hr.ne',ho.support_eq]
    exact ⟨_,hl,.inl rfl⟩
  obtain ⟨i,he|he⟩ := (h.indices _).mpr ⟨T.e.i,hv⟩
  · exact ⟨i,.inl he.symm⟩
  exact ⟨i,.inr (neg_eq_iff_eq_neg.mp he.symm)⟩
end
end PolarHeat.Exceptional
