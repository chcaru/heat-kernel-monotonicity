/-
Propagation inequality at large scaled times. It uses no asymptotic estimate for the zeros.
-/
import ClassicalGroups.Attenuation

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


theorem translated_neighbors (hn : 49 ≤ n) (ht : 0 < t) (hb : 13 ≤ n*t) :
    R (n-1) t (1/2)+R (n+1) t (1/2)-2*R n t 0 ≤ 0.525*(n:ℝ)^2 := by
  have hi : (49:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := translated (n:=n-1) (by omega) ht (by
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    nlinarith)
  have h2 := translated (n:=n+1) (by omega) ht (by rw [Nat.cast_succ];linarith)
  have h3 : 0 < R n t 0 := by cases n with
    | zero => omega
    | succ k => exact R_pos ht _ _
  rw [Translated,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h1
  rw [Translated,Nat.cast_succ] at h2
  nlinarith

theorem fourth_upper (hn : 49 ≤ n) (ht : 0 < t) (hb : 13 ≤ n*t) :
    J 4 (L n t) ≤ 4.2*(n*t)^3*fraction n t := by
  have hh := translated_neighbors hn ht hb
  rw [fourth ht]
  have he : J 2 (R n t) = 4*t^2*R n t 0*
      (R (n-1) t (1/2)+R (n+1) t (1/2)-2*R n t 0) := by
    cases n with
    | zero => omega
    | succ k => simpa only [Nat.add_sub_cancel] using curvature ht k
  have hp : 0 < R n t 0 := by cases n with
    | zero => omega
    | succ k => exact R_pos ht _ _
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity))
  have : 0 < n := by omega
  rw [fraction]
  exact le_of_eq (by field_simp;ring)

theorem gain (hn : 49 ≤ n) (ht : 0 < t) (hb : 13 ≤ n*t) :
    1.51*(1-fraction n t)-0.04*(n*t)^2*fraction n t ≤ rate n t * attenuation n t := by
  have h : 0 < n := by omega
  obtain ⟨F⟩ := factors h ht
  have hh := (fourth_estimate F ht).trans (fourth_upper hn ht hb)
  have hp := pi_sq_range.1
  have h0 := fraction_pos h ht
  have he : 8*F.total*π^2 - 10.8*(attenuation n t-0.77*F.total)*π^2 ≤
      0.43*(n*t)^3*fraction n t := by
    apply le_of_mul_le_mul_right _ (show 0 < π^2 by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right (show 4.2 ≤ 0.43*π^2 by linarith)
      (show 0 ≤ (n*t)^3*fraction n t by positivity)]
  have hg := factor_scale F h ht
  rw [rate] at hg ⊢
  have hl := mul_pos (sub_pos.mpr (fraction_lt h ht).1) (show 0 < n*t by positivity)
  field_simp at hg ⊢
  linarith only [he,hg,hl,show 0 < (n*t)^3*fraction n t by positivity]
end
end HeatKernel.FirstFoot.Ensemble
