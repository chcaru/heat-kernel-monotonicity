/-
A certificate for a complete signed root orbit and a first-weight orbit. Negative rows follow from equivariance.
-/
import PolarHeat.ReflectionIndex

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section


variable {n : ℕ} {l m t : Row n} {i j : Fin n} {B : List (Row n)} {T : Table n}


def full (B : List (Row n)) := (B.map fun l => -l).reverse ++ B

lemma mem_full : l ∈ full B ↔ l ∈ B ∨ -l ∈ B := by
  simp [full,List.mem_map,neg_eq_iff_eq_neg,or_comm]

lemma mem_signed : l ∈ signedRows B ↔ l ∈ B ∨ -l ∈ B := by
  simp [signedRows,List.mem_map,neg_eq_iff_eq_neg]

lemma dynkin_neg (l : Row n) (i : Fin n) : dynkin (-l) i = -dynkin l i := by
  simp [dynkin_eq,sum_neg_distrib]

lemma move_neg (l : Row n) (i : Fin n) : move (-l) i = -move l i := by
  ext j
  simp only [move,dynkin_neg,Pi.neg_apply]
  split <;> ring

lemma into_full {X : Blocks n} (he : X.flatten = signedRows B)
    (h : Into X B) : Stable (full B) := by
  have hh (l : Row n) (hl : l ∈ B) (i : Fin n) : move l i ∈ full B := by
    rcases h _ hl i with hv|hv
    · rw [hv,mem_full];exact Or.inl hl
    rw [he,mem_signed] at hv
    exact mem_full.mpr hv
  intro l hl i
  rcases mem_full.mp hl with hm|hm
  · exact hh _ hm i
  have ht := hh _ hm i
  rw [move_neg,mem_full,neg_neg,or_comm] at ht
  exact mem_full.mpr ht

structure Enumerates (B : List (Row n)) (t : Row n) : Prop where
  once : B.Nodup
  contains : t ∈ B
  stable : Stable B
  raise : Raises B t

theorem Enumerates.iff (h : Enumerates B t) (l : Row n) : l ∈ B ↔ Reach t l :=
  exact_orbit h.contains h.stable h.raise l

def Origins (T : Table n) := ∀ i j, dynkin (T.M i) j = if j=i then T.δ else 0
instance (T : Table n) : Decidable (Origins T) := by unfold Origins;infer_instance

structure Orbits (T : Table n) : Prop where
  dual : Origins T
  positives : ∀ l ∈ T.roots, ∀ i,0 ≤ l i
  simple : ∀ i, (fun j => if j=i then 1 else 0) ∈ T.roots
  roots : Enumerates (full T.roots) T.θ
  first : Enumerates T.waves (T.M T.first)
end
end PolarHeat.Exceptional
