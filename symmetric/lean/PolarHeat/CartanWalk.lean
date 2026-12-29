/-
A closed list with one dominant element is exactly its orbit. Raising a negative coordinate strictly increases the sum of the simple-root coefficients.
-/
import PolarHeat.ExceptionalChecks

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section


variable {n : ℕ} {l m t : Row n} {i j : Fin n} {B : List (Row n)} {T : Table n}


inductive Reach (t : Row n) : Row n → Prop
  | start : Reach t t
  | step {l : Row n} (h : Reach t l) (i : Fin n) : Reach t (move l i)

lemma move_as (l : Row n) (i j : Fin n) :
    move l i j = l j - (if j=i then dynkin l i else 0) := by
  unfold move
  split <;> simp

lemma cartan_self (i : Fin n) : cartan i i = 2 := if_pos rfl

lemma dynkin_eq (l : Row n) (i : Fin n) : dynkin l i = ∑ j, cartan i j * l j :=
  List.sum_ofFn

lemma dynkin_move (l : Row n) (i : Fin n) :
    dynkin (move l i) i = -dynkin l i := by
  rw [dynkin_eq]
  simp only [move_as,mul_sub,sum_sub_distrib,← dynkin_eq,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,if_true,cartan_self]
  ring

lemma move_twice (l : Row n) (i : Fin n) : move (move l i) i = l := by
  ext j
  rw [move_as,move_as,dynkin_move]
  split <;> ring

lemma move_sum (l : Row n) (i : Fin n) :
    ∑ j, move l i j = (∑ j,l j) - dynkin l i := by
  simp [move_as,sum_sub_distrib]

lemma Reach.mem (h : Reach t l) (ht : t ∈ B) (hb : Stable B) : l ∈ B := by
  induction h with
  | start => exact ht
  | step _ i ih => exact hb _ ih i

theorem exact_orbit (ht : t ∈ B) (hb : Stable B) (hr : Raises B t) (l : Row n) :
    l ∈ B ↔ Reach t l := by
  refine ⟨fun hl => ?_,fun he => he.mem ht hb⟩
  classical
  by_contra hn
  let S := B.toFinset.filter fun b => ¬Reach t b
  have hm (b : Row n) : b ∈ S ↔ b ∈ B ∧ ¬Reach t b := by simp [S]
  obtain ⟨a,ha,hmax⟩ := exists_max_image S (fun b => ∑ j,b j) ⟨l,(hm l).mpr ⟨hl,hn⟩⟩
  obtain ⟨ha₁,ha₂⟩ := (hm a).mp ha
  obtain rfl | ⟨i,hi⟩ := hr _ ha₁
  · exact ha₂ .start
  have he : ¬Reach t (move a i) := fun hh => ha₂ (by simpa only [move_twice] using hh.step i)
  have hx := hmax _ ((hm _).mpr ⟨hb _ ha₁ i,he⟩)
  rw [move_sum] at hx
  linarith
end
end PolarHeat.Exceptional
