/-
Strict positivity of the inverse Cartan matrix forces a positive cross term.
-/
import PolarHeat.ExceptionalLinearCost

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

open Harmonic

namespace Setup
variable (h : Setup T r m a R)
include h

theorem simple_lower (hx : integerOn (lattice a) x) (hn : x ≠ 0)
    (hd : ∀ j, 0 ≤ mark a x j) : least T r a R ≤ energy R x := by
  obtain ⟨i,hi⟩ := h.base.active hx hn hd
  rw [least,split_energy,split_energy]
  refine add_le_add (h.lengths hd hi).1 (div_le_div_of_nonneg_right ?_ (by norm_num))
  rw [fundamental,h.base.cost h.table.orbits.positives h.rows,linearCost,h.rows _ (fun v => by simp)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (compare_column h.diag.pos h.table.orbits.positives hd hi)) h.mult
  exact div_le_div_of_nonneg_right (by exact_mod_cast h.min.cost i) h.diag.pos.le

theorem paired_pos (hx : ∀ j, 0 ≤ mark a x j) (hi : 1 ≤ mark a x i) (j) :
    0 < ⟪x,fundamental T r a j⟫ := by
  have hg (u) : 0 < ⟪fundamental T r a u,fundamental T r a j⟫ := by
    rw [h.gram]
    exact div_pos (by exact_mod_cast h.table.checked.positive u j)
      (mul_pos (by exact_mod_cast h.table.checked.δpos) h.diag.pos)
  rw [h.base.dual_expand x, sum_inner]
  simp only [real_inner_smul_left]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hx _) (hg k).le)
    ⟨i,mem_univ _,mul_pos (zero_lt_one.trans_le hi) (hg _)⟩

end Setup

end
end PolarHeat.Exceptional
