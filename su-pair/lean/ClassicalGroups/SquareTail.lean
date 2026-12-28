/-
Gaussian majorants for the squared-frequency tail starting at three.
-/
import ClassicalGroups.WeightedResponse

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {q : ℝ}

def envelope (q : ℝ) (k : ℕ) := (k:ℝ)^2 * q^(k^2)

theorem envelope_ratio (h0 : 0 ≤ q) (h1 : q ≤ 0.6) (k : ℕ) (hk : 3 ≤ k) :
    envelope q (k+1) ≤ envelope q k * 0.1 := by
  have hl : (3:ℝ) ≤ k := by exact_mod_cast hk
  have he : ((k:ℝ)+1)^2 ≤ 2*(k:ℝ)^2 := by nlinarith
  have hh : q^(2*k+1) ≤ 0.05 := calc
    _ ≤ q^7 := pow_le_pow_of_le_one h0 (by linarith) (by omega)
    _ ≤ (0.6:ℝ)^7 := pow_le_pow_left₀ h0 h1 _
    _ ≤ _ := by norm_num
  rw [envelope,envelope,Nat.cast_succ,show (k+1)^2=k^2+(2*k+1) by ring,pow_add]
  calc
    _ ≤ 2*(k:ℝ)^2 * (q^(k^2) * 0.05) :=
      mul_le_mul he (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

theorem envelope_series (h0 : 0 ≤ q) (h1 : q ≤ 0.6) (k : ℕ) :
    envelope q (k+3) ≤ 9*q^9*(0.1)^k := by
  induction k with
  | zero => norm_num [envelope]
  | succ k ih =>
    rw [pow_succ (0.1:ℝ) k,← mul_assoc,show k+1+3=k+3+1 by omega]
    exact (envelope_ratio h0 h1 (k+3) (by omega)).trans (mul_le_mul_of_nonneg_right ih
      (by norm_num : (0:ℝ) ≤ 0.1))

theorem tail_of_three {f : ℕ → ℝ} {Y D : ℝ} (h : HasSum (fun k => f (k+3)) Y)
    (hd : 0 ≤ D) (h0 : 0 ≤ q) (h1 : q ≤ 0.6) (hb : ∀ k, 3 ≤ k → f k ≤ D*envelope q k) :
    Y ≤ D*(10*q^9) := by
  have hh := hasSum_geometric_of_lt_one (r := (0.1:ℝ)) (by norm_num) (by norm_num)
  rw [show D*(10*q^9) = D*(9*q^9*(1-0.1)⁻¹) by ring]
  refine hasSum_le ?_ h ((hh.mul_left _).mul_left _)
  intro k
  exact (hb _ (by omega)).trans (mul_le_mul_of_nonneg_left (envelope_series h0 h1 k) hd)

theorem tail_of_two {f : ℕ → ℝ} {Y D : ℝ} (h : HasSum (fun k => f (k+2)) Y)
    (hd : 0 ≤ D) (h0 : 0 ≤ q) (h1 : q ≤ 0.6) (hb : ∀ k, 2 ≤ k → f k ≤ D*envelope q k) :
    Y ≤ D*(4*q^4+10*q^9) := by
  have hh : HasSum (fun k => f (k+3)) (Y-f 2) := by
    simpa using (hasSum_nat_add_iff' 1).mpr h
  have he := hb 2 le_rfl
  norm_num [envelope] at he
  linarith only [he,tail_of_three hh hd h0 h1 (fun k hk => hb k (by omega))]


theorem harmonic_nat (hn : 0 < n) (ht : 0 < t) (p : ℕ)
    (hq : exp (-rate n t) ≤ q) (k : ℕ) :
    |harmonic n p t k| ≤ amplitude n p t 0 * q^(k^2) := by
  have hh : 0 ≤ amplitude n p t 0 := le_trans (abs_nonneg _) (amplitude_bound hn ht p 0)
  apply (harmonic_bound hn ht p k).trans
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hh
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hq _)
  rw [lattice,← exp_nat_mul]
  push_cast
  exact le_of_eq (by ring_nf)
end
end HeatKernel.FirstFoot.Ensemble
