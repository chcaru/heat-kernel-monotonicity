/-
The first-frequency test with the pole value on the right. Subtract the scalar variance before estimating the tail.
-/
import ClassicalGroups.PoleTransfer

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {q B : ℝ}

theorem nonpos_frequency (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t)
    (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6) (hb : 0 ≤ B) (hc : 2*B ≤ 1)
    (h : harmonic n 1 t 1 ≤ 0) :
    standard n t * ((2*n*t*C n t-4*t^2*mixed n t)/(8*π^2)-B*C n t) +
      B*amplitude n 1 t 0 ≤ amplitude n 1 t 0*band q := by
  have h0 := (exp_pos _).le.trans hq
  have ha := (abs_nonneg _).trans (amplitude_bound (Fin.pos b) ht 1 0)
  let f := fun k : ℕ => ((k:ℝ)^2-2*B)*harmonic n 1 t k
  let Y := standard n t * ((2*n*t*C n t-4*t^2*mixed n t)/(8*π^2)-B*C n t) +
    B*amplitude n 1 t 0
  have hf : HasSum (fun k => f (k+1)) Y := by
    simpa only [f,Nat.cast_succ] using weighted_frequency hn b ht B
  have ht' : HasSum (fun k => f (k+2)) (Y-f 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hf
  have h1 : f 1 ≤ 0 := by
    norm_num only [f,Nat.cast_one,one_pow]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h
  apply le_trans (show Y ≤ Y-f 1 by linarith only [h1])
  apply tail_of_two ht' ha h0 hu
  intro k hk
  have hr : (2:ℝ) ≤ k := by exact_mod_cast hk
  rw [envelope,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (harmonic_nat (Fin.pos b) ht 1 hq k))
    (show 0 ≤ (k:ℝ)^2-2*B by nlinarith)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem exposed (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t)
    (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6) (ha : 1 ≤ rate n t)
    (h : harmonic n 1 t 1 ≤ 0) :
    (1-fraction n t-4*rate n t*band q)*polePrice n t ≤ pressure n t := by
  have hi := Fin.pos b
  have he := rate_pos hi ht
  let v := (1-fraction n t)/(4*rate n t)
  have hb : 0 ≤ v := div_nonneg (sub_nonneg.mpr (fraction_lt hi ht).1.le) (by positivity)
  have hc : 2*v ≤ 1 := by
    unfold v
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [fraction_pos hi ht]
  have hh := nonpos_frequency hn b ht hq hu hb hc h
  have hs : (2*n*t*C n t-4*t^2*mixed n t)/(8*π^2)-v*C n t =
      -(fraction n t * bump n t)/(4*rate n t) := by
    unfold v rate fraction mixed
    field_simp; ring
  rw [hs] at hh
  have := standard_pos hi ht
  unfold v at hh
  rw [polePrice,pressure]
  field_simp at hh ⊢
  linarith only [hh]
end
end HeatKernel.FirstFoot.Ensemble
