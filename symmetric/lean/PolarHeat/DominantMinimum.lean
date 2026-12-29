/-
Characterize the dominant minimizers and both choices at the conjugate E6 node.
-/
import PolarHeat.RootColumns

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


def fundamental (T : Table n) (r : ℝ) (a : Fin n → V) (i) := weight r (weights T a) i

def least (T : Table n) (r : ℝ) (a : Fin n → V) (R : ι → Factor V) :=
  energy R (fundamental T r a T.first)

structure Setup (T : Table n) (r m : ℝ) (a : Fin n → V) (R : ι → Factor V) : Prop where
  table : Certified T
  min : Best T
  diag : Diagram r a
  mult : 0 ≤ m
  rows : Rows r m a T.roots R

namespace Setup
variable (h : Setup T r m a R)
include h

lemma base : Frame r a (weights T a) := h.diag.frame h.table.checked h.table.orbits

lemma gram (i j) : ⟪fundamental T r a i,fundamental T r a j⟫ = (T.M i j:ℝ)/((T.δ:ℝ)*r) := by
  rw [fundamental,fundamental,weight,weight,rescale,rescale,real_inner_smul_left,
    real_inner_smul_right,h.diag.gram_dual h.table.checked h.table.orbits]
  have hr := h.diag.pos
  have ht : 0 < (T.δ:ℝ) := by exact_mod_cast h.table.checked.δpos
  field_simp

lemma lengths (hd : ∀ j,0 ≤ mark a x j) (hi : 1 ≤ mark a x i) :
    ‖fundamental T r a T.first‖^2 ≤ ‖x‖^2 ∧
    (‖x‖^2 = ‖fundamental T r a T.first‖^2 →
      x = fundamental T r a i ∧ (i = T.first ∨ i = T.second)) := by
  have ht : 0 < (T.δ:ℝ)*r := mul_pos (by exact_mod_cast h.table.checked.δpos) h.diag.pos
  have hp (j) : 0 ≤ ⟪fundamental T r a j,fundamental T r a i⟫ := by
    rw [h.gram]
    exact div_nonneg (by exact_mod_cast (h.table.checked.positive j i).le) ht.le
  obtain ⟨ha,hb⟩ := h.base.closer hp hd hi
  have hg (i) : ‖fundamental T r a i‖^2 = (T.M i i:ℝ)/((T.δ:ℝ)*r) :=
    (real_inner_self_eq_norm_sq _).symm.trans (h.gram i i)
  have he : ‖fundamental T r a T.first‖^2 ≤ ‖fundamental T r a i‖^2 := by
    rw [hg,hg]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.min.least i) ht.le
  refine ⟨he.trans ha,fun hx => ?_⟩
  have hf := he.antisymm (ha.trans_eq hx)
  refine ⟨hb (hx.trans hf),h.min.equality i ?_⟩
  rw [hg,hg] at hf
  exact_mod_cast (div_left_inj' ht.ne').mp hf

lemma dominant (hx : integerOn (lattice a) x) (hn : x ≠ 0)
    (hd : ∀ j,0 ≤ mark a x j) (he : energy R x ≤ least T r a R) :
    x = fundamental T r a T.first ∨ x = fundamental T r a T.second := by
  obtain ⟨i,hi⟩ := h.base.active hx hn hd
  have hc : linearCost R (fundamental T r a T.first) ≤ linearCost R x := by
    rw [fundamental,h.base.cost h.table.orbits.positives h.rows,linearCost,h.rows _ (fun v => by simp)]
    refine mul_le_mul_of_nonneg_left (le_trans ?_
      (compare_column h.diag.pos h.table.orbits.positives hd hi)) h.mult
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.min.cost i) h.diag.pos.le
  obtain ⟨hl,hq⟩ := h.lengths hd hi
  rw [least,split_energy,split_energy] at he
  obtain ⟨hz,hi'⟩ := hq (by linarith)
  rw [hz]
  exact hi'.imp (congrArg _) (congrArg _)

end Setup
end
end PolarHeat.Exceptional
