/-
Energies and phases of the fundamental weights in the all-orderings convention.
-/
import ClassicalGroups.Spread

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

open Gaussian Lattice

def base (n : ℕ) : Fin n → ℤ := fun i => i.val

def band (n k : ℕ) : Fin n → ℤ := fun i => i.val - if i.val < k then 1 else 0

theorem band_inc (n k : ℕ) : StrictMono (band n k) := by
  intro i j hij
  simp only [band]
  split_ifs <;> omega

theorem base_rev (n : ℕ) : base n = staircase n ∘ Fin.revPerm := by
  ext
  simp [base,staircase,consecutive]
  omega

theorem base_total (n : ℕ) : ∑ i, base n i = (Weyl.degree n:ℤ) := by
  rw [base_rev,← stair_sum]
  exact Equiv.sum_comp _ _

theorem range_part {A : Type} [AddCommMonoid A] {k : ℕ} (hk : k ≤ n) (f : ℕ → A) :
    ∑ i : Fin n, (if i.val < k then f i.val else 0) = ∑ i ∈ range k, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f i else 0),← sum_filter]
  congr 1
  ext i
  simp
  omega

theorem band_total {k : ℕ} (hk : k ≤ n) : ∑ i, band n k i = (Weyl.degree n:ℤ) - k := by
  unfold band
  rw [sum_sub_distrib,range_part hk (fun _ => (1:ℤ)),← base_total]
  simp [base]

theorem band_squares {k : ℕ} (hk : k ≤ n) :
    squares (band n k) = squares (base n) + (2*k-(k:ℝ)^2) := by
  have he : ∀ i, ((band n k i):ℝ)^2 = ((base n i):ℝ)^2 +
      if i.val < k then 1-2*(i.val:ℝ) else 0 := by
    intro i
    unfold base band
    split <;> push_cast <;> ring
  simp only [squares,he,sum_add_distrib]
  rw [range_part hk (fun i => 1-2*(i:ℝ))]
  congr 1
  clear he hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring


theorem base_energy (hn : 0 < n) : casimir (base n) = 0 := by
  rw [base_rev,Torus.casimir_permute,casimir_trivial hn]

theorem degree_real (n : ℕ) : (Weyl.degree n:ℝ) = n*((n:ℝ)-1)/2 := by
  have h := congrArg ((↑):ℤ → ℝ) (stair_sum n)
  rw [Int.cast_sum,(stair_sums n).1,Int.cast_natCast] at h
  exact h.symm

theorem band_energy (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    casimir (band n k) = k*((n:ℝ)-k)*(n+1)/n := by
  have h := base_energy hn
  rw [casimir,base_total,Int.cast_natCast,degree_real] at h
  rw [casimir,band_total hk,band_squares hk,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,degree_real]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp at h ⊢
  linear_combination (n:ℝ) * h

def first (n : ℕ) := ((n:ℝ)^2-1)/n

theorem first_pos (hn : 2 ≤ n) : 0 < first n := by
  have hc : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (by nlinarith) (by linarith)

theorem band_gap {k : ℕ} (hk : 0 < k) (hm : k < n) :
    first n < casimir (band n k) ∨
    (first n = casimir (band n k) ∧ (k = 1 ∨ k + 1 = n)) := by
  have hn : 0 < n := by omega
  rw [band_energy hn hm.le,first]
  by_cases h : k = 1 ∨ k + 1 = n
  · refine .inr ⟨?_,h⟩
    rcases h with rfl|rfl <;> push_cast <;> ring
  left
  have he : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hf : (k:ℝ)+1 < n := by exact_mod_cast (show k+1 < n by omega)
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  linarith [mul_pos (mul_pos (sub_pos.mpr he) (sub_pos.mpr hf)) (show (0:ℝ) < n+1 by positivity)]
end
end HeatKernel.FirstFoot.Transitions
