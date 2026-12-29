/-
Decide each possible connected diagram, retaining all three small positive lattices.
-/
import PolarHeat.PeriodSigned
import PolarHeat.PeriodExceptional

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ADE
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {S : Set V} {x y z v w q : V} {L : Submodule ℤ V}
    {i j k n : ℕ} {p : ℕ → V}


open FlatLaw

omit [InnerProductSpace ℝ V] in
lemma negate_one (x : V) (s : Set V) :
    Submodule.span ℤ (insert x s) = Submodule.span ℤ (insert (-x) s) := by
  rw [Submodule.span_insert,Submodule.span_insert]
  congr 1
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> apply Set.singleton_subset_iff.mpr
  · simpa using (ℤ ∙ (-x)).neg_mem (Submodule.mem_span_singleton_self (-x))
  exact (ℤ ∙ x).neg_mem (Submodule.mem_span_singleton_self x)

lemma Chain.length_one (c : Chain S r p 1) (hr : 0 < r) :
    Block (Submodule.span ℤ (nodes p 1)) := by
  have he : nodes p 1 = {step p 0} := by
    ext x
    constructor
    · rintro ⟨i,(hi : i < 1),rfl⟩
      rw [show i = 0 by omega];exact Set.mem_singleton _
    rintro rfl;exact Chain.node (by decide)
  rw [he]
  apply Block.line
  intro h
  have ht := c.gram (i := 0) (j := 0) (by decide) (by decide)
  rw [h,inner_zero_left,if_pos rfl] at ht
  linarith

lemma Chain.length_two (c : Chain S r p 2) (hr : 0 < r) :
    Block (Submodule.span ℤ (nodes p 2)) := by
  have he : nodes p 2 = {step p 0,step p 1} := by
    ext x
    constructor
    · rintro ⟨i,(hi : i < 2),rfl⟩
      interval_cases i <;> simp
    rintro (rfl|h)
    · exact Chain.node (by decide)
    rw [Set.mem_singleton_iff.mp h];exact Chain.node (by decide)
  rw [he,negate_one]
  apply Block.triangular r _ _ hr
  · rw [norm_neg];exact c.side 1 (by decide) 0 (by decide) (by decide)
  · exact c.side 2 (by decide) 1 (by decide) (by decide)
  rw [inner_neg_left,c.gram (by decide) (by decide)]
  norm_num

lemma Chain.short_fork (c : Chain S r p 3) (hr : 0 < r) (a : Hook p 3 1 x r)
    (hs : ‖x‖^2 = 2*r) : Block (Submodule.span ℤ (insert x (nodes p 3))) := by
  have he : nodes p 3 = {step p 1,step p 0,step p 2} := by
    ext x
    constructor
    · rintro ⟨i,(hi : i < 3),rfl⟩
      interval_cases i <;> simp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl) <;> exact Chain.node (by decide)
  rw [he,Set.insert_comm,negate_one]
  apply Block.checkerboard r _ _ _ _ hr
  · rw [norm_neg];exact c.side 2 (by decide) 1 (by decide) (by decide)
  · exact hs
  · exact c.side 1 (by decide) 0 (by decide) (by decide)
  · exact c.side 3 (by decide) 2 (by decide) (by decide)
  · rw [inner_neg_left,real_inner_comm,a.edge,neg_neg]
  · rw [inner_neg_left,c.gram (by decide) (by decide)];norm_num
  · rw [inner_neg_left,c.gram (by decide) (by decide)];norm_num
  · exact a.other _ (by decide) (by decide)
  · exact a.other _ (by decide) (by decide)
  rw [c.gram (by decide) (by decide)]
  norm_num

theorem Shape.block [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]
    (h : Shape r S) (hr : 0 < r) (he : L = Submodule.span ℤ S) (hn : ¬RayRise L) :
    Block L := by
  cases h with
  | @path U p n c =>
    by_cases h₀ : 3 ≤ n
    · exact (hn (c.letterA hr h₀ he)).elim
    have hp := c.length
    rw [he]
    rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
    · exact c.length_one hr
    exact c.length_two hr
  | @fork U p n x c hk hs a =>
    by_cases h₀ : 4 ≤ n
    · exact (hn (c.letterD hr h₀ a hs he)).elim
    have : n = 3 := by omega
    subst n
    rw [he]
    exact c.short_fork hr a hs
  | exceptional c hk hm hs a => exact (hn (c.letterE hr hk hm a hs he)).elim
end
end PolarHeat.ADE
