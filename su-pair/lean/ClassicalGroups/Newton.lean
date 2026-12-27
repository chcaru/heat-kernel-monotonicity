/-
Complete homogeneous polynomials in Newton interpolation. The recurrence
has no denominators, including at coincident nodes.
-/
import Mathlib

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

variable {r : ℕ} {R : Type*} [CommSemiring R]

def basis : {r : ℕ} → (Fin r → R) → ℕ → Fin r → R
  | 0, _, _ => Fin.elim0
  | r+1, x, k => Fin.cons (α := fun _ => R) ((x 0)^k) (fun j : Fin r =>
      ∑ l ∈ range k, x 0 ^ (k - 1 - l) * basis (Fin.tail x) l j)

@[simp] theorem basis_zero (x : Fin (r+1) → R) (k : ℕ) : basis x k 0 = x 0^k := by
  rw [basis, Fin.cons_zero]

theorem basis_succ (x : Fin (r+1) → R) (k : ℕ) (j : Fin r) :
    basis x k j.succ = ∑ l ∈ range k, x 0 ^ (k - 1 - l) * basis (Fin.tail x) l j := by
  rw [basis, Fin.cons_succ]

theorem basis_step (x : Fin (r+1) → R) (k : ℕ) (j : Fin r) :
    basis x (k+1) j.succ = x 0 * basis x k j.succ + basis (Fin.tail x) k j := by
  rw [basis_succ, basis_succ, sum_range_succ, mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, ← pow_succ', show k-1-i+1 = k-i by have := mem_range.mp hi; omega]

theorem basis_vanish (x : Fin r → R) {k : ℕ} {j : Fin r} (h : k < j.val) :
    basis x k j = 0 := by
  induction r generalizing k with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    cases j using Fin.cases with
    | zero => simp at h
    | succ i =>
      rw [basis_succ]
      apply sum_eq_zero
      intro l hl
      have h' := mem_range.mp hl
      rw [ih _ (by simp at h; omega : l < i.val),mul_zero]

@[simp] theorem basis_diag (x : Fin r → R) (j : Fin r) : basis x j.val j = 1 := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    cases j using Fin.cases with
    | zero => simp
    | succ i =>
      rw [Fin.val_succ,basis_step,basis_vanish x (by simp),ih,mul_zero,zero_add]

theorem basis_last (x : Fin (r+1) → R) :
    basis x (r+1) (Fin.last r) = ∑ i, x i := by
  induction r with
  | zero => simp [Fin.last_zero]
  | succ r ih =>
    rw [← Fin.succ_last, basis_step, ih, Fin.sum_univ_succ x]
    have he : basis x (r+1) (Fin.last r).succ = 1 := basis_diag x (Fin.last r).succ
    rw [he,mul_one]
    rfl


theorem basis_diff_sum (x : Fin (r+1) → R) {a b : ℕ} (hab : a ≤ b) (j : Fin r) :
    x 0 ^ (b-a) * basis x a j.succ +
    ∑ l ∈ Ico a b, x 0 ^ (b - 1 - l) * basis (Fin.tail x) l j = basis x b j.succ := by
  rw [basis_succ,basis_succ,← sum_range_add_sum_Ico _ hab,mul_sum]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  rw [← mul_assoc,← pow_add,show b-a+(a-1-l) = b-1-l by have := mem_range.mp hl; omega]

theorem basis_bound {S : Type*} [NormedCommRing S] [NormOneClass S]
    (x : Fin r → S) {B : ℝ} (hb : 0 ≤ B) (h : ∀ i, ‖x i‖ ≤ B) (k : ℕ) (j : Fin r) :
    ‖basis x k j‖ ≤ (B+1)^k := by
  induction k generalizing r with
  | zero =>
    by_cases hh : 0 < j.val
    · simp [basis_vanish x hh]
    rw [show 0 = j.val by omega, basis_diag, norm_one]
    exact one_le_pow₀ (by linarith)
  | succ k ih =>
    cases r with
    | zero => exact Fin.elim0 j
    | succ r =>
      cases j using Fin.cases with
      | zero =>
        rw [basis_zero]
        exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ((h 0).trans
          (by linarith)) _)
      | succ i =>
        rw [basis_step]
        have h' := ih (Fin.tail x) (fun j => h j.succ) i
        have ht := mul_le_mul (h 0) (ih x h i.succ) (norm_nonneg _) hb
        exact (norm_add_le ..).trans ((add_le_add ((norm_mul_le ..).trans ht) h').trans_eq
          (by ring))

theorem basis_continuous {S : Type*} [CommSemiring S] [TopologicalSpace S]
    [IsTopologicalSemiring S] (k : ℕ) (j : Fin r) :
    Continuous (fun x : Fin r → S => basis x k j) := by
  induction r generalizing k with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    cases j using Fin.cases with
    | zero => simp only [basis_zero]; fun_prop
    | succ j =>
      simp only [basis_succ]
      exact continuous_finsetSum _ fun l _ =>
        ((continuous_apply _).pow _).mul ((ih l j).comp (continuous_pi fun i =>
          continuous_apply i.succ))

theorem basis_differentiable {𝕜 : Type*} [NontriviallyNormedField 𝕜] (k : ℕ) (j : Fin r) :
    Differentiable 𝕜 (fun x : Fin r → 𝕜 => basis x k j) := by
  induction r generalizing k with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    cases j using Fin.cases with
    | zero => simp only [basis_zero]; fun_prop
    | succ j =>
      simp only [basis_succ]
      apply Differentiable.fun_sum
      intro l _
      exact (show Differentiable 𝕜 (fun x : Fin (r+1) → 𝕜 => x 0 ^ (k-1-l)) by fun_prop).mul
        ((ih l j).comp (differentiable_pi.mpr fun i => differentiable_apply i.succ))


theorem map_basis {S : Type*} [CommSemiring S] (f : R →+* S) (x : Fin r → R)
    (k : ℕ) (j : Fin r) : f (basis x k j) = basis (fun i => f (x i)) k j := by
  induction r generalizing k with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    cases j using Fin.cases with
    | zero => simp [map_pow]
    | succ i =>
      rw [basis_succ,basis_succ,map_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [map_mul,map_pow,ih]
      rfl
end
end HeatKernel.ClassicalGroups
