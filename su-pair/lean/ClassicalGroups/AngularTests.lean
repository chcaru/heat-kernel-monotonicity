/-
The unconditional middle range and fixed-constant insertion bounds used in the written argument.
-/
import ClassicalGroups.LateSlope

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {t w q : ℝ}

theorem middle (hn : 14 ≤ n) (b : Fin n) (ht : π^2/(6*((n:ℝ)-1)) ≤ t) :
    deriv (ShortTime.F b) t < 0 := by
  refine EarlyPeak.from_first hn b (le_trans ?_ ht)
  have hi : (14:ℝ) ≤ n := by exact_mod_cast hn
  apply div_le_div_of_nonneg_left (by positivity) (by linarith)
  linarith

theorem mean_positive (hn : 2 ≤ n) (ht : 0 < t) : 0 < C n t := by
  have hi : 0 < n := by omega
  obtain ⟨m,hm,hc⟩ := Transitions.first_label hn
  have H := C_sum hi ht
  have he := H.summable.le_tsum (unpack (m,0)) (fun _ _ => tilted_nonneg hn ht _)
  rw [H.tsum_eq] at he
  refine lt_of_lt_of_le ?_ he
  rw [tiltedC,class_law hi,show unpack (m,0) = m.val by ext i; simp [unpack],hc]
  have := scale_pos n ht 0
  have := Transitions.first_pos hn
  unfold Transitions.mass g
  positivity

theorem move_strict (hn : 0 < n) (ht : 0 < t) (hb : 5.5 ≤ n*t) :
    0.9*n*exp (-(n*t)) - fraction n t/(2*(n*t)*n) < C n t/(n:ℝ)^2 := by
  have hh := Improved.move_price hn ht hb
  rw [currentPrice] at hh
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ n*t by positivity)
  have he : (n:ℝ)*t*(fraction n t/(2*(n*t)*n)) = fraction n t/(2*n) := by field_simp
  have hc : (n:ℝ)*t*(C n t/(n:ℝ)^2) = t/n*C n t := by field_simp
  rw [mul_sub,he,hc]
  linarith only [hh,show 0 < (n:ℝ)^2*t*exp (-(n*t)) by positivity]

def M2 (n : ℕ) (t : ℝ) := mixed n t/((n:ℝ)^2*C n t)

theorem second_ratio (hn : 2 ≤ n) (ht : 0 < t) :
    -deriv (deriv (realE n 1 t)) 0/(2*(n*t)*realE n 1 t 0) = 1-2*(n*t)*M2 n t := by
  have hi : 0 < n := by omega
  have := mean_positive hn ht
  have := standard_pos hi ht
  rw [weighted_second hn ht,weighted_zero hi ht,M2]
  field_simp
  ring
end
end HeatKernel.FirstFoot.Ensemble
