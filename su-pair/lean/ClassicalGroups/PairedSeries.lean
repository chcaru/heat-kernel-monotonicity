/-
Three paired cosine sums measuring the value gap and both curvatures.
-/
import ClassicalGroups.HalfResponse

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def signK (k : ℕ) := (-1:ℝ)^k
def pair (n : ℕ) (t : ℝ) (k : ℕ) := harmonic n 0 t k
def zig (n : ℕ) (t : ℝ) (k : ℕ) := (1-signK k)*pair n t k
def powerPair (n : ℕ) (t : ℝ) (k : ℕ) := (k:ℝ)^2*pair n t k

theorem pair_pos (b : Fin n) (ht : 0 < t) (k : ℕ) : 0 < pair n t k := by
  rw [pair,harmonic,amplitude,spectrum_zero b ht,Complex.ofReal_re]
  exact mul_pos (exp_pos _) (MatrixHeat.density_pos (Fin.pos b) ht _)

theorem sign_bound (k : ℕ) : signK k ∈ Set.Icc (-1:ℝ) 1 :=
  abs_le.mp (by simp [signK])

theorem half_cos (k : ℕ) : cos (speed k*(1/2)) = signK k := by
  rw [show speed k*(1/2)=(k:ℝ)*π by unfold speed;push_cast;ring,cos_nat_mul_pi];rfl

theorem half_sum (b : Fin n) (ht : 0 < t) :
    HasSum (fun k => signK (k+1)*pair n t (k+1))
      ((standard n t*ratio n t-amplitude n 0 t 0)/2) := by
  have h := fold_series (harmonic_fourier b ht (by decide : 0 ≤ 1) (1/2))
    fun k => by simp [harmonic_even (Fin.pos b) ht,speed]
  convert h using 1 <;> try rfl
  · ext k;rw [half_cos,pair,mul_comm]
  rw [ordinary_half ht];simp [harmonic_zero,speed]

theorem zig_sum (b : Fin n) (ht : 0 < t) :
    HasSum (fun k => zig n t (k+1)) (standard n t*gap n t/2) := by
  have h := (zero_sum b ht (by decide : 0 ≤ 1)).sub (half_sum b ht)
  convert h using 1 <;> try rfl
  · ext k;rw [zig,sub_mul,one_mul];rfl
  rw [ordinary_zero ht,gap];ring

theorem powerPair_sum_zero (b : Fin n) (ht : 0 < t) :
    HasSum (fun k => powerPair n t (k+1)) (standard n t*(1-fraction n t)/(4*rate n t)) := by
  convert square_sum b ht (by decide : 0 ≤ 1) using 1 <;> try rfl
  · ext k;simp [powerPair,pair,mul_comm]
  rw [ordinary_second b ht (.inl rfl),ordinary_zero ht,fraction,rate]
  have := Fin.pos b
  field_simp;ring

theorem powerPair_sum_half (b : Fin n) (ht : 0 < t) :
    HasSum (fun k => signK (k+1)*powerPair n t (k+1))
      (standard n t*ratio n t*(1-opposite n t)/(4*rate n t)) := by
  have h := fold_series (second_series b ht (by decide : 0 ≤ 1) (1/2))
    fun k => by simp [harmonic_even (Fin.pos b) ht,speed]
  convert h using 1 <;> try rfl
  · ext k;rw [half_cos,powerPair,pair];push_cast;ring
  rw [ordinary_second b ht (.inr rfl),ordinary_half ht,opposite,rate]
  have := Fin.pos b
  push_cast;field_simp;ring


theorem amplitude_le (b : Fin n) (ht : 0 < t) :
    amplitude n 0 t 0 ≤ standard n t * (1-gap n t/2) := by
  have h := zero_sum b ht (by decide : 0 ≤ 1)
  rw [ordinary_zero ht] at h
  have hh := hasSum_le (fun k => show zig n t (k+1) ≤ 2*harmonic n 0 t (k+1:ℕ) by
    rw [zig]
    exact mul_le_mul_of_nonneg_right (by linarith [(sign_bound (k+1)).1]) (pair_pos b ht _).le)
    (zig_sum b ht) (h.mul_left 2)
  linarith
end
end HeatKernel.FirstFoot.Ensemble
