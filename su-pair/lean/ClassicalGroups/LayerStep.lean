/-
One-sided Laguerre recurrence and its contraction error near the turning point.
-/
import ClassicalGroups.LayerScale

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def allowance (m : ℕ) (z d : ℝ) := (d*gap z+1)/(m*gap z^2)

theorem allowance_nn (w : Scale m T z) (h : 0 ≤ x) : 0 ≤ allowance m z x := by
  have := w.gap_pos
  unfold allowance
  positivity

theorem contract (w : Scale m T z) (d : ℝ) :
    d/m + (1-gap z) * allowance m z (d+1) ≤ allowance m z d := by
  have := w.rank
  have := w.gap_pos
  unfold allowance
  field_simp
  linarith [sq_nonneg (gap z)]

theorem estimate_step (w : Scale m T z) (hb : b ≤ m) (hd : (m:ℝ)-b ≤ D)
    (hp : 0 < x) (hl : rho z*x ≤ y) (hu : y ≤ (rho z+allowance m z (D+1))*x) :
    0 < y ∧ rho z*y ≤ y - b/(2*T)*x ∧
      y - b/(2*T)*x ≤ (rho z+allowance m z D)*y := by
  have ht := w.pos
  have hm := w.rank
  have hr := w.rho_pos
  have he := w.sigma_bounds.1
  have hh : 0 < y := (mul_pos hr hp).trans_le hl
  have hi : (b:ℝ) ≤ m := by exact_mod_cast hb
  have hv : (b:ℝ)/(2*T) ≤ sigma z * rho z := by
    rw [← w.price]
    exact div_le_div_of_nonneg_right hi (by positivity)
  refine ⟨hh,?_,?_⟩
  · have ht' := mul_le_mul_of_nonneg_left hl he.le
    have he' := mul_le_mul_of_nonneg_right hv hp.le
    rw [rho] at ht' he' ⊢
    linarith
  have hd' := (sub_nonneg.mpr hi).trans hd
  have h1 : (↑m/(2*T)-b/(2*T))*x ≤ D/m*y := by
    have h2 : (↑m/(2*T)-b/(2*T)) ≤ D/m*rho z := by
      have h3 : (↑m/(2*T)-b/(2*T)) = ((↑m-b)/m)*(↑m/(2*T)) := by field_simp
      rw [h3,w.price]
      exact mul_le_mul (div_le_div_of_nonneg_right hd (by positivity))
        (mul_le_of_le_one_left hr.le (by linarith [w.sigma_bounds.2])) (by positivity)
        (by positivity)
    exact (mul_le_mul_of_nonneg_right h2 hp.le).trans (by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left hl (by positivity))
  have h2 : sigma z*(y-rho z*x) ≤ (1-gap z) * allowance m z (D+1) * y := by
    refine (mul_le_mul_of_nonneg_left (show y-rho z*x ≤ allowance m z (D+1)*x by
      linarith only [hu]) he.le).trans ?_
    have hn := allowance_nn w (show 0 ≤ D+1 by linarith)
    rw [← mul_assoc,mul_right_comm _ (allowance _ _ _) x,mul_right_comm _ (allowance _ _ _) y]
    apply mul_le_mul_of_nonneg_right _ hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by linarith [w.gap_lt] : 0 ≤ 1-gap z))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold sigma; nlinarith [w.gap_lt,w.rho_bounds.1]) hp.le
  rw [w.price] at h1
  have h3 := mul_le_mul_of_nonneg_right (contract w D) hh.le
  unfold rho at h1 h2 ⊢
  linarith only [h1,h2,h3]
end
end HeatKernel.FirstFoot.Layer
