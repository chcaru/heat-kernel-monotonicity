/-
Signed columns in the two orientations and their exact charges.
-/
import ClassicalGroups.DiagramCost

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


def hgt (k : Fin n) := min k.val (n-k.val)
def left (k : Fin n) : Shape n := fun i => if i < k then -1 else 0
def right (k : Fin n) : Shape n := fun i => if i < k then 0 else 1
def lower (k : Fin n) : Prop := k.val ≤ n-k.val
instance (k : Fin n) : Decidable (lower k) := Nat.decLe _ _
def col (k : Fin n) : Shape n := if lower k then left k else right k
def reflected (p : Shape n) : Shape n := fun i => -p i.rev

theorem dual_D (p : Shape n) : D (reflected p) = D p := by
  have he : base n + reflected p =
      fun i => (-((base n+p) ∘ Fin.revPerm)) i + ((n:ℤ)-1) := by
    ext i
    simp [reflected,base,Fin.val_rev];omega
  rw [D,he,size_shift,← Real.sqrt_sq_eq_abs,sq,reflect_product,← sq,permute,
    Real.sqrt_sq_eq_abs,D]

theorem dual_col (k : Fin n) (h : ¬ lower k) :
    ∃ j : Fin n, j.val = n-k.val ∧ right k = reflected (left j) := by
  unfold lower at h
  refine ⟨⟨n-k.val,by omega⟩,rfl,?_⟩
  ext i
  simp only [right,reflected,left,Fin.lt_def,Fin.val_rev]
  split_ifs <;> omega

theorem col_mono (k : Fin n) : Monotone (col k) := by
  intro i j hij
  simp only [col,ite_apply,left,right]
  split_ifs <;> omega

theorem col_mass (k : Fin n) :
    ∑ i, col k i = if lower k then -(hgt k:ℤ) else (hgt k:ℤ) := by
  have he : ∑ i : Fin n, (if i<k then (1:ℤ) else 0) = k.val := by
    simpa using range_part (Nat.le_of_lt k.isLt) (fun _ => (1:ℤ))
  split
  next h =>
    rw [col,if_pos h,hgt,min_eq_left h]
    rw [← he,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by unfold left;split <;> simp
  next h =>
    have hh : right k = fun i => 1 - (if i < k then (1:ℤ) else 0) := by
      ext i;unfold right;split <;> ring
    rw [col,if_neg h,hh,hgt,min_eq_right (le_of_not_ge h),sum_sub_distrib,he]
    simp

theorem energy_col (k : Fin n) :
    (k.val:ℝ)*(n-k.val) ≤ C (col k) := by
  have hh : base n + col k =
      fun i => band n k.val i + if lower k then 0 else 1 := by
    ext i
    simp only [col,Pi.add_apply,ite_apply,left,right,Fin.lt_def,band,base]
    split_ifs <;> ring
  have hn := Fin.pos k
  rw [C,hh,energy_shift hn,band_energy hn k.isLt.le,le_div_iff₀ (by positivity)]
  have hk : (k.val:ℝ) ≤ n := by exact_mod_cast k.isLt.le
  linarith [mul_nonneg (show (0:ℝ) ≤ k.val by positivity) (sub_nonneg.mpr hk)]
end
end HeatKernel.FirstFoot.LateTime
