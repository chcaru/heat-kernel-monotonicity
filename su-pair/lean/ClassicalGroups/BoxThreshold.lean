/-
Tilt the column product at the first integer above a quarter period.
-/
import ClassicalGroups.ClearZero

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

def mark (n : ℕ) := n / 4 + 1

theorem mark_ge (hn : 5 ≤ n) : (2:ℝ) ≤ mark n := by
  exact_mod_cast (show 2 ≤ mark n by unfold mark;omega)

theorem neg_mark (hn : 0 < n) (g : Counts n) (hc : cosine 1 (base n+draw g) < 0) :
    mark n ≤ boxes g := by
  have h := (phase_draw hn g hc).2
  have he := (div_pos_iff_of_pos_right (by positivity : (0:ℝ) < n)).mp
    ((neg_pos.mpr hc).trans_le h)
  have ha : n < 4*boxes g := by
    exact_mod_cast (show (n:ℝ) < 4*boxes g by linarith)
  unfold mark;omega

theorem cost_order {a c d : ℝ} (hn : 5 ≤ n) (hb : 1 ≤ b) (ht : b ≤ n*t)
    (hd : (mark n:ℝ) ≤ d) (h1 : d/2*n ≤ a) (h2 : a ≤ n*d) (h3 : a ≤ c) :
    c*exp (-t*c) ≤ n*d*(exp (b-n*t)*exp (-(b/n)*a)) := by
  have hi : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hp := pos_of_mul_pos_right (show 0 < n*t by linarith) hn'.le
  have ha : (n:ℝ) ≤ a := by nlinarith [mark_ge hn]
  refine (energy_order (hn'.trans_le ha) (by nlinarith) h3).trans ?_
  refine mul_le_mul h2 ?_ (exp_pos _).le (hn'.le.trans (ha.trans h2))
  rw [← exp_add,exp_le_exp]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ha)]

def fee (n : ℕ) (b u t : ℝ) := n*(mark n:ℝ)*exp (b-n*t-u*mark n)

theorem fee_nn (n : ℕ) (b u t : ℝ) : 0 ≤ fee n b u t := by unfold fee;positivity

theorem energy (hn : 5 ≤ n) (hb : 1 ≤ b) (hu : 1 ≤ u) (ht : b ≤ n*t) (g : Counts n)
    (hc : cosine 1 (base n+draw g) < 0) :
    -cosine 1 (base n+draw g) * (C (draw g)*exp (-t*C (draw g))) ≤
      fee n b u t * exp (u*boxes g-b/n*amount g) := by
  have hp : 0 < n := by omega
  have hd : (mark n:ℝ) ≤ boxes g := by exact_mod_cast neg_mark hp g hc
  have he := cost_order hn hb ht hd (limits g).1 (limits g).2 (paid hp g).1
  have ha : -cosine 1 (base n+draw g) ≤ 1 := by
    rw [cos_eq,neg_le]
    exact neg_one_le_cos _
  apply (mul_le_mul_of_nonneg_left he (neg_nonneg.mpr hc.le)).trans
  apply (mul_le_of_le_one_left (by positivity) ha).trans
  have hi := energy_order (by linarith [mark_ge hn] : 0 < (mark n:ℝ))
    (by nlinarith [mark_ge hn] : 1 ≤ u*mark n) hd
  have hh := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ (n:ℝ)*exp (b-n*t+u*boxes g-b/n*amount g) by positivity)
  unfold fee
  convert hh using 1
  · rw [mul_mul_mul_comm (n:ℝ) (exp _) (boxes g:ℝ),← exp_add,← exp_add]
    ring_nf
  rw [mul_mul_mul_comm (n:ℝ) (exp _) (mark n:ℝ),mul_assoc ((n:ℝ)*mark n),← exp_add,← exp_add]
  ring_nf
end
end HeatKernel.FirstFoot.LateTime.Finite
