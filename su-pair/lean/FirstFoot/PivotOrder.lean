/-
After reversing just the block of orders at one, the change of rows is triangular.
-/
import FirstFoot.PivotUnit

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {m d j a b : ℕ} {t : ℝ}

def reorder (d j : ℕ) (i : Fin (d+j+1)) : Fin (d+j+1) :=
  ⟨if i.val = 0 then 0 else if i.val ≤ j then j+1-i.val else i.val,by split_ifs <;> omega⟩

theorem reorder_inv (d j : ℕ) : Function.Involutive (reorder d j) := by
  intro i
  simp only [Fin.ext_iff,reorder]
  split_ifs <;> omega

def perm (d j : ℕ) := (reorder_inv d j).toPerm

theorem off_band (d j : ℕ) (t : ℝ) {i k : Fin (d+j+1)}
    (hk : reorder d j i < reorder d j k) : basis d j t i k = 0 := by
  have hi : i ≠ k := by rintro rfl; exact lt_irrefl _ hk
  rw [basis,changeRows,Matrix.of_apply]
  split
  · subst i
    exact Matrix.one_apply_ne hi
  rename_i h0
  rw [div_eq_mul_inv]
  apply mul_eq_zero_of_left
  apply ladder_support
  intro r hr hu
  rw [Matrix.one_apply,if_neg]
  simp only [Fin.lt_def,reorder] at hk
  simp only [Fin.ext_iff,atOrder]
  unfold rightDer consecutive at *
  simp only [Fin.ext_iff,Fin.val_zero] at h0
  split_ifs at * <;> omega

end SliceLimit

end
end HeatKernel.FirstFoot
