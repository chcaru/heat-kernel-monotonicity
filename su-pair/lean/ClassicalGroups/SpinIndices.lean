/-
Finite indices for the determinant expansion.
-/
import ClassicalGroups.IdentifySlice

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

open Plan

abbrev Spin (m : ℕ) := Fin (m+1) → Fin 11
abbrev Choice (m : ℕ) := Fin (m+1) → Fin 17
abbrev Index (m : ℕ) := Spin m × Equiv.Perm (Fin (m+1)) × Choice m

def site {m : ℕ} (v : Spin m) (i : Fin (m+1)) := shift (v i).val

def height (h : ℕ) (j : Fin (m+1)) := last m h j.val

theorem height_le {h : ℕ} (j : Fin (m+1)) : height h j ≤ m+h := by
  unfold height last
  split <;> omega

def atom (q r : ℕ) (k : ℤ) (l : ℕ) := if l ≤ q then entry q r k l else 0

def charge (M : ℕ) (k : ℤ) := ((M:ℤ)*k^2+k).toNat
def address (M : ℕ) (v : Spin m) := ∑ j, charge M (site v j)
def degreeOf (h : ℕ) (l : Choice m) := ∑ j, (height h j - (l j).val)

def factor (h : ℕ) (v : Spin m) (σ : Equiv.Perm (Fin (m+1))) (l : Choice m) :=
  ∏ j, atom (height h j) (σ j).val (site v j) (l j).val

def coeff (h : ℕ) (i : Index m) : ℤ := (Equiv.Perm.sign i.2.1 : ℤ)*factor h i.1 i.2.1 i.2.2

theorem sum_indices (m : ℕ) : ∑ i : Fin (m+1), i.val = m*(m+1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id]
  simp [mul_comm]

theorem sum_height (m h : ℕ) : ∑ i : Fin (m+1), height h i = m*(m+1)/2 + h := by
  have he (i : Fin (m+1)) : height h i = i.val + if i = Fin.last m then h else 0 := by
    simp only [height,last,Fin.ext_iff,Fin.val_last]
    split_ifs <;> omega
  simp only [he,sum_add_distrib,sum_indices,sum_ite_eq',mem_univ,if_true]

theorem degree_bound {p : Plan} {h : ℕ} (hh : h ≤ 4) (l : Choice p.m) :
    degreeOf h l ≤ p.degree := by
  exact (sum_le_sum fun i _ => Nat.sub_le (height h i) ((l i).val)).trans
    (by rw [sum_height,Plan.degree];omega)
end
end HeatKernel.FirstFoot.CentralCheck
