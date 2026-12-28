/-
Reverse the order of the exponents and charge the negative coefficients of discarded rows to the last retained row.
-/
import ClassicalGroups.WaveDerivative

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

variable {x : ℝ}

theorem waves_append (d x : ℝ) (ps : Rows) (p : Coeffs) :
    waves d x (ps ++ [p]) = waves d x ps + exp (d*x)^ps.length * atReal x p := by
  induction ps with
  | nil => simp [waves]
  | cons q ps ih =>
    rw [List.cons_append,waves,ih,waves,List.length_cons,pow_succ]
    ring

theorem reverse_eq (x : ℝ) (ps : Rows) :
    exp (2*x)*waves 2 x ps.reverse = exp (2*x)^ps.length * stack x ps := by
  induction ps with
  | nil => simp [waves,stack]
  | cons p ps ih =>
    rw [List.reverse_cons,waves_append,List.length_reverse,stack,List.length_cons,pow_succ,
      mul_add,ih,show -2*x = -(2*x) by ring,exp_neg]
    field_simp
    ring

theorem reverse_result {ps : Rows} (h : positiveOn r ps.reverse = true) (hx : 0 ≤ x) :
    0 ≤ stack x ps := by
  refine nonneg_of_mul_nonneg_right (a := exp (2*x)^ps.length) ?_ (by positivity)
  rw [← reverse_eq]
  exact mul_nonneg (exp_pos _).le (positiveOn_spec h x hx)

theorem clip_le (hx : 0 ≤ x) (p : Coeffs) :
    atReal x (clipNegative p) ≤ 0 ∧ atReal x (clipNegative p) ≤ atReal x p := by
  induction p with
  | nil => simp [clipNegative,atReal]
  | cons a p ih =>
    simp only [clipNegative,atReal,Int.cast_min,Int.cast_zero]
    exact ⟨add_nonpos (min_le_right ..) (mul_nonpos_of_nonneg_of_nonpos hx ih.1),
      add_le_add (min_le_left ..) (mul_le_mul_of_nonneg_left ih.2 hx)⟩

theorem charge_le (hx : 0 ≤ x) (ps : Rows) :
    atReal x (charges ps) ≤ 0 ∧ atReal x (charges ps) ≤ exp (-2*x)*stack x ps := by
  have ha : exp (-2*x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  induction ps with
  | nil => simp [charges,atReal,stack]
  | cons p ps ih =>
    have hb := clip_le hx p
    rw [charges,at_plus,stack]
    have hh := add_nonpos hb.1 ih.1
    exact ⟨hh,(le_mul_of_le_one_left hh ha).trans
      (mul_le_mul_of_nonneg_left (add_le_add hb.2 ih.2) (exp_pos _).le)⟩

theorem fold_le (hx : 0 ≤ x) (r : ℕ) (ps : Rows) :
    stack x (foldRows r ps) ≤ stack x ps := by
  induction r generalizing ps with
  | zero =>
    cases ps with
    | nil => simp [foldRows]
    | cons p ps =>
      simp only [foldRows,stack,mul_zero,add_zero,at_plus]
      exact add_le_add le_rfl (charge_le hx ps).2
  | succ r ih =>
    cases ps with
    | nil => simp [foldRows]
    | cons p ps =>
      rw [foldRows,stack,stack]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih ps) (exp_pos _).le)
end
end HeatKernel.FirstFoot.CentralCheck
