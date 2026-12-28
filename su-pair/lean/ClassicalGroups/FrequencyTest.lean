/-
A sufficient inequality for the negative time derivative. All integer frequencies are included.
-/
import ClassicalGroups.SquareTail

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {q B : ℝ}

def band (q : ℝ) := 4*q^4+10*q^9

theorem weighted_frequency (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t) (B : ℝ) :
    HasSum (fun k : ℕ => (((k:ℝ)+1)^2-2*B) * harmonic n 1 t (k+1:ℕ))
      (standard n t * ((2*n*t*C n t - 4*t^2*mixed n t)/(8*π^2) - B*C n t) +
      B*amplitude n 1 t 0) := by
  have h := (square_sum b ht (le_refl 1)).sub ((zero_sum b ht (le_refl 1)).mul_left (2*B))
  convert h using 1 <;> try rfl
  · ext k;ring
  rw [weighted_zero (Fin.pos b) ht,weighted_second hn ht]
  ring

theorem nonpositive_band (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t)
    (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6) (hb : 0 ≤ B) (hc : 2*B ≤ 1)
    (hd : band q ≤ B*(1+2*q^4)) (h : harmonic n 1 t 1 ≤ 0) :
    2*n*t*C n t - 4*t^2*mixed n t ≤ 8*π^2*B*C n t := by
  have h0 := (exp_pos _).le.trans hq
  have ha : 0 ≤ amplitude n 1 t 0 :=
    (abs_nonneg _).trans (amplitude_bound (Fin.pos b) ht 1 0)
  let f := fun k : ℕ => ((k:ℝ)^2-2*B)*harmonic n 1 t k
  let Y := standard n t * ((2*n*t*C n t-4*t^2*mixed n t)/(8*π^2)-B*C n t) +
    B*amplitude n 1 t 0
  have hf : HasSum (fun k => f (k+1)) Y := by
    simpa only [f,Nat.cast_succ] using weighted_frequency hn b ht B
  have ht' : HasSum (fun k => f (k+3)) (Y-(f 1+f 2)) := by
    simpa [sum_range_succ] using (hasSum_nat_add_iff' 2).mpr hf
  have h1 : f 1 ≤ 0 := by
    simp only [f,Nat.cast_one,one_pow]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h
  have h2 : f 2 ≤ (4-2*B)*(amplitude n 1 t 0*q^4) := by
    norm_num [f]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact (le_abs_self _).trans (harmonic_nat (Fin.pos b) ht 1 hq 2)
  have he : Y-(f 1+f 2) ≤ amplitude n 1 t 0*(10*q^9) := by
    apply tail_of_three ht' ha h0 hu
    intro k hk
    have hr : (3:ℝ) ≤ k := by exact_mod_cast hk
    rw [envelope,mul_left_comm]
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (harmonic_nat (Fin.pos b) ht 1 hq k))
      (show 0 ≤ (k:ℝ)^2-2*B by nlinarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hY : Y ≤ B*amplitude n 1 t 0 := by
    unfold band at hd
    linarith only [he,h1,h2,mul_le_mul_of_nonneg_right hd ha]
  unfold Y at hY
  rw [add_le_iff_nonpos_left] at hY
  have hh := nonpos_of_mul_nonpos_right hY (standard_pos (Fin.pos b) ht)
  rw [sub_nonpos,div_le_iff₀ (by positivity)] at hh
  linarith only [hh]


def fraction (n : ℕ) (t : ℝ) := 2*t*R n t 0/n
def expense (n : ℕ) (t : ℝ) := fraction n t * (C n t + bump n t)

theorem expense_eq (n : ℕ) (t : ℝ) : expense n t = 2*t*mixed n t/n := by
  unfold expense fraction mixed;ring

theorem frequency_test (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t)
    (hq : exp (-rate n t) ≤ q) (hu : q ≤ 0.6) (hb : 0 ≤ B) (hc : 2*B ≤ 1)
    (hd : band q ≤ B*(1+2*q^4))
    (h : expense n t + 4*rate n t*B*C n t < C n t) : deriv (ShortTime.F b) t < 0 := by
  have he : 0 < harmonic n 1 t 1 := by
    by_contra! he
    have hh := nonpositive_band hn b ht hq hu hb hc hd he
    have := Fin.pos b
    rw [expense_eq,rate] at h
    field_simp at h
    linarith only [hh,h]
  rw [harmonic,amplitude,spectrum_one b ht,Complex.neg_re,Complex.ofReal_re] at he
  exact neg_pos.mp (pos_of_mul_pos_right he (exp_pos _).le)
end
end HeatKernel.FirstFoot.Ensemble
