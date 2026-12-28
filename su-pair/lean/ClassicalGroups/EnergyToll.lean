/-
Removal of the Casimir weight without losing any fraction of the exponential tilt.
-/
import ClassicalGroups.PhaseToll

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}


def bill (n : ℕ) (t : ℝ) := 2*n*exp (cutoff n-n*t-n/4)

theorem bill_nn (n : ℕ) (t : ℝ) : 0 ≤ bill n t := by unfold bill;positivity

theorem late_pos (hn : 49 ≤ n) (ht : cutoff n ≤ n*t) : 0 < t :=
  pos_of_mul_pos_right (show 0 < n*t by linarith [(cutoff_bounds hn).1]) (Nat.cast_nonneg n)

theorem energy_order {a c : ℝ} (ha : 0 < a) (hal : 1 ≤ t*a) (hc : a ≤ c) :
    c*exp (-t*c) ≤ a*exp (-t*a) := by
  have hh : c ≤ a*exp (t*(c-a)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) ha.le)
    linarith only [mul_le_mul_of_nonneg_right hal (sub_nonneg.mpr hc)]
  apply (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq
  rw [mul_assoc,← exp_add,show t*(c-a)+ -t*c = -t*a by ring]

theorem charged_energy {a c d : ℝ} (hn : 49 ≤ n) (ht : cutoff n ≤ n*t)
    (hd : n/4 ≤ d) (h1 : d/2*n ≤ a) (h2 : a ≤ n*d) (h3 : a ≤ c) :
    c*exp (-t*c) ≤ n*d*(exp (cutoff n-n*t)*exp (-(cutoff n/n)*a)) := by
  have hi : (49:ℝ) ≤ n := by exact_mod_cast hn
  have hp := late_pos hn ht
  have hn' : (0:ℝ) < n := by linarith
  have ha : (n:ℝ) ≤ a := by nlinarith
  refine (energy_order (hn'.trans_le ha) (by nlinarith [(cutoff_bounds hn).1]) h3).trans ?_
  refine mul_le_mul h2 ?_ (exp_pos _).le (hn'.le.trans (ha.trans h2))
  rw [← exp_add,exp_le_exp]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ha)]

theorem tilted_energy (hn : 49 ≤ n) (ht : cutoff n ≤ n*t) (g : Counts n)
    (hc : cosine 1 (base n+draw g) < 0) :
    -cosine 1 (base n+draw g) *
      (C (draw g)*exp (-t*C (draw g))) ≤
        bill n t * exp ((boxes g:ℝ)-cutoff n/n*charge g) := by
  have hp : 0 < n := by omega
  obtain ⟨hd,hf⟩ := phase_draw hp g hc
  have he := charged_energy hn ht hd (base_charge g) (charge_upper g) (estimate hp g).1
  apply (mul_le_mul_of_nonneg_left he (neg_nonneg.mpr hc.le)).trans
  have hh := mul_le_mul_of_nonneg_right hf (show 0 ≤ n*(boxes g:ℝ) by positivity)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [show 8*((boxes g:ℝ)-n/4)/n*(n*boxes g) = 8*((boxes g:ℝ)-n/4)*boxes g by field_simp]
  have hr : (49:ℝ) ≤ n := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_right (phase_toll hr hd) (by positivity)).trans_eq ?_
  simp only [bill,mul_assoc,← exp_add]
  ring_nf
end
end HeatKernel.FirstFoot.LateTime
