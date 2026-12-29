/-
Identify the three remaining branches with the certified Cartan numbering in the exceptional calculation.
-/
import PolarHeat.PeriodCoordinates
import PolarHeat.FlatExceptional

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ADE
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {S : Set V} {x y z v w q : V} {L : Submodule ℤ V}
    {i j k n : ℕ} {p : ℕ → V}


open PDE FlatLaw Exceptional

def tree (p : ℕ → V) (x : V) (n : ℕ) (i : Fin (n+1)) :=
  if i.val = 1 then x else step p (i.val-1)

omit [InnerProductSpace ℝ V] in
lemma tree_range (p : ℕ → V) (x : V) (hn : 5 ≤ n) :
    Set.range (tree p x n) = insert x (nodes p n) := by
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    unfold tree
    split
    · exact Set.mem_insert ..
    exact Set.mem_insert_of_mem _ ⟨i.val-1,show i.val-1 < n by omega,rfl⟩
  rintro (rfl|⟨i,(hi : i < n),rfl⟩)
  · exact ⟨⟨1,by omega⟩,by simp [tree]⟩
  by_cases he : i = 0
  · exact ⟨0,by simp [tree,he]⟩
  exact ⟨⟨i+1,by omega⟩,by simp [tree,he]⟩

set_option maxHeartbeats 650000 in
lemma tree_gram (c : Chain S r p n) (hn : 5 ≤ n) (a : Hook p n 2 x r) (hs : ‖x‖^2 = 2*r)
    (i j : Fin (n+1)) :
    ⟪tree p x n i,tree p x n j⟫ = r * (cartan i j:ℝ) := by
  have hu (u) (hu : u < n) : ⟪x,step p u⟫ = if u = 2 then -r else 0 := by
    split
    · subst u;exact a.edge
    exact a.other u hu ‹_›
  have hv (u) (h : u < n) : ⟪step p u,x⟫ = if u = 2 then -r else 0 :=
    (real_inner_comm ..).trans (hu u h)
  have hi : i.val-1 < n := by omega
  have hj : j.val-1 < n := by omega
  simp only [tree,cartan,bond,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Fin.ext_iff]
  split_ifs <;> first | omega | (rw [real_inner_self_eq_norm_sq,hs];norm_num;ring) |
    (rw [hu _ hj];split <;> first | omega | norm_num) |
    (rw [hv _ hi];split <;> first | omega | norm_num) |
    (rw [c.gram hi hj]; split_ifs <;> first | omega | (norm_num <;> ring))

lemma Chain.letterE [FiniteDimensional ℝ V] (c : Chain S r p n) (hr : 0 < r) (hn : 5 ≤ n)
    (hm : n ≤ 7) (a : Hook p n 2 x r) (hs : ‖x‖^2 = 2*r)
    [DiscreteTopology L] [IsZLattice ℝ L] (hL : L = Submodule.span ℤ (insert x (nodes p n))) :
    RayRise L := by
  rw [← tree_range p x hn] at hL
  change L = Exceptional.lattice (tree p x n) at hL
  subst L
  have g : Diagram r (tree p x n) :=
    ⟨hr,full_span (L := Exceptional.lattice (tree p x n))
      (Submodule.span_le_restrictScalars ..),tree_gram c hn a hs⟩
  have ht : Nonempty (ESeries (n+1)) := by
    interval_cases n
    · exact ⟨.six⟩
    · exact ⟨.seven⟩
    exact ⟨.eight⟩
  exact FlatLaw.exceptional g ht.some
end
end PolarHeat.ADE
