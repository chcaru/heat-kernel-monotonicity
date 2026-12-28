/-
Strict log concavity of the central value in inverse time above six times the degree.
-/
import ClassicalGroups.WindowJets

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}


theorem rho_le (w : Range n T) : ShortTime.rho n/T ≤ 5/36*((n:ℝ)^2-1) := by
  have hp : π^2 ≤ 10 := by nlinarith [pi_pos,pi_lt_d2]
  have hn : 0 ≤ (n:ℝ)^2-1 := by nlinarith [w.real]
  rw [div_le_iff₀ w.pos,ShortTime.rho]
  linarith [mul_le_mul_of_nonneg_right hp (mul_nonneg w.nreal.le hn),
    mul_le_mul_of_nonneg_right w.rank hn]

def slope (n : ℕ) (T : ℝ) := ShortTime.order n/T - ShortTime.rho n/T^2 -
  ShortTime.decay n + deriv (normalizedR n) T / normalizedR n T

theorem scale (w : Range n T) : T*slope n T = score n T := by
  have ht := w.pos
  rw [slope,score,ShortTime.correction,mul_add,mul_sub,mul_sub,mul_div_cancel₀ _ ht.ne',
    show T*(ShortTime.rho n/T^2) = ShortTime.rho n/T by field_simp]
  ring

theorem rational_deriv (n : ℕ) (ht : 0 < T) :
    HasDerivAt (fun x => ShortTime.order n/x - ShortTime.rho n/x^2 - ShortTime.decay n)
      ((-ShortTime.order n + 2*(ShortTime.rho n/T))/T^2) T := by
  refine ((((hasDerivAt_const T (ShortTime.order n)).div (hasDerivAt_id' T) ht.ne').sub
    ((hasDerivAt_const T (ShortTime.rho n)).div ((hasDerivAt_id' T).pow 2)
      (sq_pos_of_pos ht).ne')).sub_const _).congr_deriv ?_
  norm_num;field_simp;ring

theorem slope_deriv (w : Range n T) : ∃ a, HasDerivAt (slope n) a T ∧ a < 0 := by
  obtain ⟨h,h',_⟩ := jets w
  have hp := normalized_pos w.npos w.pos
  refine ⟨_,(rational_deriv n w.pos).add (h'.div h hp.ne'),?_⟩
  let v := ShortTime.order n
  let f := normalizedR n T
  have ha : T^2 * deriv (deriv (normalizedR n)) T / f ≤ (n:ℝ)^2/18 :=
    (div_le_iff₀ hp).mpr (bounds w).2.2
  have hh : -v + 2*(ShortTime.rho n/T) + (n:ℝ)^2/18 < 0 := by
    unfold v ShortTime.order dimHalf
    nlinarith [rho_le w,w.real]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg T)
  rw [mul_zero,mul_add,mul_div_cancel₀ _ (sq_pos_of_pos w.pos).ne']
  refine lt_of_le_of_lt (add_le_add le_rfl (le_trans ?_ ha)) hh
  unfold f
  field_simp
  nlinarith [sq_nonneg (T*deriv (normalizedR n) T)]

theorem anti (hn : 14 ≤ n) : StrictAntiOn (slope n) (Set.Ici (6*n:ℝ)) := by
  have h (x : ℝ) (hx : x ∈ Set.Ici (6*n:ℝ)) := slope_deriv (show Range n x from ⟨hn,hx⟩)
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun x hx => (h _ hx).choose_spec.1.continuousAt.continuousWithinAt)
  intro x hx
  obtain ⟨a,he,ha⟩ := h _ (interior_subset hx)
  rw [he.deriv];exact ha
end
end HeatKernel.FirstFoot.EarlyPeak
