/-
Enclose the translated coefficients by directed integer division.
-/
import ClassicalGroups.WaveReversal

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

variable {a b c Q N : ℤ} {x u : ℝ}

theorem floor_le {a b : ℤ} (hb : 0 < b) : ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b := by
  rw [le_div_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem discount_le (hc : 0 < c) (ha : (a:ℝ)/c ≤ u) (hb : u ≤ (b:ℝ)/c)
    (hx : 0 ≤ x) (p : Coeffs) :
    atReal x (discount a b c p) ≤ u*atReal x p := by
  have h (z : ℤ) : ((min (z*a) (z*b) / c:ℤ):ℝ) ≤ u*z := by
    refine (floor_le hc).trans ?_
    rw [Int.cast_min,Int.cast_mul,Int.cast_mul,← min_div_div_right (by positivity),
      mul_div_assoc,mul_div_assoc,mul_comm u]
    rcases le_total 0 (z:ℝ) with hz|hz
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left ha hz)
    exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left hb hz)
  induction p with
  | nil => simp [discount,atReal]
  | cons y p ih =>
    rw [discount,atReal,atReal,mul_add,mul_left_comm u x]
    exact add_le_add (h y) (mul_le_mul_of_nonneg_left ih hx)

def Price (N Q : ℤ) := 0 ≤ Q ∧ (Q:ℝ)/precision ≤ exp (-2*N) ∧
    exp (-2*N) ≤ ((Q:ℝ)+1)/precision

theorem shifted_le (hp : Price N Q) (hx : 0 ≤ x) (i : ℕ) (ps : Rows) :
    stack x (shifted N Q i ps) ≤ exp (-2*N)^i * stack (N+x) ps := by
  have hb : (0:ℤ) < precision := by unfold precision;positivity
  induction ps generalizing i with
  | nil => simp [shifted,stack]
  | cons p ps ih =>
    have he := pow_le_pow_left₀
      (show (0:ℝ) ≤ Q/((precision:ℤ):ℝ) by have := hp.1;positivity) hp.2.1 i
    have hf := pow_le_pow_left₀ (exp_pos _).le hp.2.2 i
    rw [div_pow,← Int.cast_pow,← Int.cast_pow] at he
    rw [div_pow,← Int.cast_pow,← Int.cast_one (R:=ℝ),← Int.cast_add,← Int.cast_pow] at hf
    have hw := discount_le (pow_pos hb i) he hf hx (move N p)
    rw [at_move] at hw
    rw [shifted,stack,stack,mul_add]
    refine add_le_add hw ((mul_le_mul_of_nonneg_left (ih (i+1)) (exp_pos _).le).trans_eq ?_)
    rw [pow_succ,mul_add,exp_add]
    ring

theorem certified {ps : Rows} (hp : Price N Q) (ht : (N:ℝ) ≤ T)
    (h : certify N Q ps = true) : 0 ≤ stack T ps := by
  have hx := sub_nonneg.mpr ht
  have h0 := (reverse_result h hx).trans (fold_le hx 4 _)
  simpa using h0.trans (shifted_le hp hx 0 ps)
end
end HeatKernel.FirstFoot.CentralCheck
